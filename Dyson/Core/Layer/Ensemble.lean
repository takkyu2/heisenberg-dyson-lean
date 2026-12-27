module
public import Dyson.Core.Layer.Record
public import Dyson.Core.Revelation.Spin

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}

abbrev Room (L k : ℕ) := Memory (Site L) (Edge L) k
abbrev Scenario (L k : ℕ) := Signals k (Edge L)

def phase (h : ℝ) (π : Equiv.Perm α) := Z (fun _ => Real.exp (-h)) π

def clock (s h : ℝ) (F : Room L k → ℝ) :=
  poisson s (fun e => Equiv.swap e.1 (tip e)) (fun u => phase h u.1 * F u) / pinZ L s h ∅

def meshMean (ρ : Bits (Edge L) → Equiv.Perm (Site L)) (s h : ℝ) (n : ℕ)
    (f : Sheet (Edge L) n → ℝ) :=
  avg (fun _ => s/n) (fun x => phase h (endMap ρ x) * f x) /
  avg (fun _ => s/n) (fun x : Sheet (Edge L) n => phase h (endMap ρ x))

theorem phase_pos (π : Equiv.Perm α) (h : ℝ) : 0 < phase h π :=
  Z_pos (fun _ => Real.exp_pos _) _

theorem pin_pos (hs : 0 ≤ s) (h : ℝ) : 0 < pinZ L s h ∅ := by
  rw [pinZ_field hs]; exact mul_pos (Real.exp_pos _) (fieldZ_positive hs h)

theorem sum_phase (h : ℝ) (w : Equiv.Perm α → ℝ) :
    ∑ π, w π * phase h π = softTotal (Real.exp (-h)) w ∅ := by
  rw [soft_spin]
  simp only [phase,Z,pay,prod_const,Finset.mul_sum]
  rw [sum_comm,← Equiv.sum_comp (spinSets α)]
  refine sum_congr rfl fun σ _ => ?_
  change (∑ π, w π * (if Revelation.Closed (plain π) (down σ) then _ else _)) = _
  simp [Revelation.down_fixed,Finset.sum_mul,mul_ite,ite_mul,eq_comm]
  rfl

def Physical (ρ : Bits (Edge L) → Equiv.Perm (Site L)) :=
  Day ρ (fun e => Equiv.swap e.1 (tip e))

variable {ρ : Bits (Edge L) → Equiv.Perm (Site L)}

theorem Physical.end_limit (hD : Physical ρ) (s : ℝ) (V : Equiv.Perm (Site L) → ℝ) :
    Tendsto (fun n : ℕ => avg (fun _ => s/n) (fun x : Sheet (Edge L) n => V (endMap ρ x)))
      atTop (𝓝 (∑ π, priorPerm L s π * V π)) :=
  law_limit hD s V

theorem Physical.phase_limit (hD : Physical ρ) (s h : ℝ) :
    Tendsto (fun n : ℕ => avg (fun _ => s/n)
      (fun x : Sheet (Edge L) n => phase h (endMap ρ x))) atTop (𝓝 (pinZ L s h ∅)) := by
  simpa only [sum_phase,pinZ] using hD.end_limit s (phase h)

theorem Physical.clock_limit [NeZero k] (hD : Physical ρ) (hs : 0 ≤ s) (h : ℝ)
    (F : Room L k → ℝ) :
    Tendsto (fun m : ℕ => meshMean ρ s h (k*m) (fun x => F (endMap ρ x,record x)))
      atTop (𝓝 (clock s h F)) := by
  have ht : Tendsto (fun m : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (NeZero.pos k)) tendsto_id
  exact (poisson_limit hD s (fun u : Room L k => phase h u.1 * F u)).div
    ((hD.phase_limit s h).comp ht) (pin_pos hs h).ne'

theorem panel_mean [NeZero n] (hL : 2 ∣ L) (s h : ℝ) (f : Sheet (Edge L) n → ℝ) :
    meshMean (shuffleDay hL) s h n f =
      mean (cubic n hL).panel (fun _ => s/n) (fugacity n h) f := by
  simp only [mean,Switches.norm,together,meshMean,phase,endMap]
  rw [show Wt (cubic n hL).panel (fugacity n h) =
    fun x => Z (fun _ => Real.exp (-h)) (partialRun (fun i => shuffleDay hL (row x i)) n)
      from funext fun x => Wt_cubic hL x h]
  simp_rw [mul_comm (f _)]

def serial (σ : ι → Equiv.Perm α) (x : Bits ι) : Equiv.Perm α :=
  (univ.toList.map fun i => if x i then σ i else 1).prod

theorem serial_day (σ : ι → Equiv.Perm α) : Day (serial σ) σ := by
  constructor
  · simp [serial,off]
  intro i
  have he (l : List ι) (hn : l.Nodup) :
      (l.map fun j => if lit i j then σ j else 1).prod = if i ∈ l then σ i else 1 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hn
      rw [List.map_cons,List.prod_cons,ih hn.2]
      by_cases hj : j=i
      · subst j; simp [lit,hn.1]
      simp [lit,sub_other hj,off,Ne.symm hj]
  rw [serial,he _ (nodup_toList _)]
  simp

def edgeSwap (e : Edge L) := Equiv.swap e.1 (tip e)

theorem default_physical (L : ℕ) [NeZero L] : Physical (L:=L) (serial edgeSwap) :=
  serial_day _

theorem marginal [NeZero k] (s : ℝ) (V : Equiv.Perm (Site L) → ℝ) :
    poisson s edgeSwap (fun u : Room L k => V u.1) = ∑ π, priorPerm L s π * V π := by
  apply tendsto_nhds_unique (poisson_limit (serial_day _) s _)
  exact ((default_physical L).end_limit s V).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (NeZero.pos k)) tendsto_id)

theorem clock_perm [NeZero k] (s h : ℝ) (V : Equiv.Perm (Site L) → ℝ) :
    clock s h (fun u : Room L k => V u.1) =
      (∑ π, priorPerm L s π * (phase h π * V π)) / pinZ L s h ∅ := by
  exact congrArg (· / pinZ L s h ∅) (marginal (k:=k) s (fun π => phase h π * V π))

theorem clock_const [NeZero k] (hs : 0 ≤ s) (h c : ℝ) :
    clock s h (fun _ : Room L k => c) = c := by
  rw [clock_perm s h (fun _ => c)]
  simp only [← mul_assoc,← Finset.sum_mul,sum_phase]
  exact mul_div_cancel_left₀ _ (pin_pos hs h).ne'

end Dyson.Core.Layer
