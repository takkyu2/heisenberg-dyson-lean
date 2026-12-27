module
public import Dyson.Core.Boundary.Delete

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}
variable {D : Finset ι}

def expectation (σ : ι → Equiv.Perm α) (s h : ℝ) (F : Signals k ι → ℝ) :=
  poisson s σ (fun a => phase h a.1 * F a.2) /
    poisson s σ (fun a : Memory α ι k => phase h a.1)

def discrete (ρ : Bits ι → Equiv.Perm α) (p h : ℝ) (f : Sheet ι n → ℝ) :=
  avg (fun _ => p) (fun x => phase h (endMap ρ x) * f x) /
    avg (fun _ => p) (fun x : Sheet ι n => phase h (endMap ρ x))

def sever (D : Finset (Edge L)) (s h : ℝ) (F : Scenario L k → ℝ) :=
  expectation (mute D edgeSwap) s h (F ∘ purge D)

variable [NeZero k]
theorem phase_ge (π : Equiv.Perm α) (h : ℝ) : 1 ≤ phase h π := by
  refine le_trans ?_ (single_le_sum (s:=univ)
    (f:=fun U => if U.image π = U then pay (fun _ => Real.exp (-h)) U else 0)
    (fun V _ => ?_) (mem_univ ∅))
  · simp [pay]
  split
  · exact (pay_pos (fun _ => Real.exp_pos _) _).le
  exact le_rfl

theorem poisson_pos (σ : ι → Equiv.Perm α) (hs : 0 ≤ s) (h : ℝ) :
    0 < poisson s σ (fun a : Memory α ι k => phase h a.1) := by
  apply lt_of_lt_of_le zero_lt_one
  apply ge_of_tendsto (poisson_limit (serial_day σ) s _)
  filter_upwards [fine (k:=k) hs] with m hm
  exact (avg_const _ 1).ge.trans (avg_mono
    (normal hm.2.1 (hm.2.2.trans (by norm_num)) _) fun _ => phase_ge _ _)

theorem expectation_limit {ρ : Bits ι → Equiv.Perm α} {σ : ι → Equiv.Perm α}
    (hD : Day ρ σ) (hs : 0 ≤ s) (h : ℝ) (F : Signals k ι → ℝ) :
    Tendsto (fun m : ℕ => discrete ρ (s/((k*m:ℕ):ℝ)) h
      (fun x : Sheet ι (k*m) => F (record x))) atTop (𝓝 (expectation σ s h F)) :=
  (poisson_limit hD s (fun u => phase h u.1 * F u.2)).div
    (poisson_limit hD s (fun u : Memory α ι k => phase h u.1)) (poisson_pos σ hs h).ne'

theorem expect_eq (hs : 0 ≤ s) (h : ℝ) (F : Scenario L k → ℝ) :
    expectation edgeSwap s h F = observe s h F :=
  tendsto_nhds_unique (expectation_limit (serial_day _) hs h F)
    (observe_limit (default_physical _) hs h F)

theorem cut_discrete [NeZero m] (hL : 2 ∣ L) (D : Finset (Edge L))
    (p h : ℝ) (F : Scenario L k → ℝ) :
    mean (cubic (k*m) hL).panel (lower (span (k*m) D) (fun _ => p))
      (fugacity (k*m) h) (fun x => F (record x)) =
    discrete (shuffleDay hL ∘ hide D) p h
      (fun x : Sheet (Edge L) (k*m) => (F ∘ purge D) (record x)) := by
  have he (x : Sheet (Edge L) (k*m)) :
      Wt (cubic (k*m) hL).panel (fugacity (k*m) h) x = phase h (endMap (shuffleDay hL) x) :=
    Wt_cubic hL x h
  simp only [Switches.mean,together,Switches.norm,lower_avg,discrete,he,hidden_end,hidden_record,
    Function.comp_apply,mul_comm (F _)]

end Dyson.Core.Boundary
