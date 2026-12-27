module
public import Dyson.Core.Enclosure.Graph

@[expose] public section
noncomputable section
namespace Dyson.Core.Enclosure
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Extension (site place row radius bill Band)
open Islands (wall)
open Watch (mask)
open Bridge (carry Program)
open Refresh (logbook)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {i o : M.Grid} {D : Finset M.Grid}
variable {b₀ : ℝ}
open Bridge (tariff blockSize openFloor shortTime short_unit open_pos)
open Islands (allowance clean)
variable {ρ : ℝ}
variable {τ : ℝ} {u : Point}

def origin (m k : ℕ) (a : Root M) := Extension.arrow m k M a
def neighbor (m k : ℕ) (v : Point) (a : Root M) := v + origin m k (a.shift v)

structure Spans (m k N : ℕ) (τ : ℝ) (v : Point) (a : Root M) : Prop where
  well : Shelves.Well m k a
  start : near 0 (origin m k a) N
  finish : near 0 (neighbor m k v a) N
  point : a.i ∉ a.B → Link (network N τ a) 0 (origin m k a)
  both : Link (network N τ a) (origin m k a) (neighbor m k v a)

def Speed (R r : ℕ) (ρ : ℝ) (a : Root M) :=
  ∀ u ∈ cube 0 r, long R (a.shift u) ≤ ρ/2

theorem spans (ha : Safe s m k r C ρ a) (hb : Safe s m k r C ρ (a.shift v))
    (hv : near 0 v 1) (hL : 2*N < M.L) (hn : r+R+1 ≤ N)
    (hτ : 0 < τ) (ht : vol R*τ ≤ ρ/2) (hz : Speed R r ρ a) :
    Spans m k N τ v a := by
  have hx : near 0 (origin m k a) N := ha.inside.mono (by omega)
  have hy : near 0 (neighbor m k v a) N := (shift_in hv hb.inside).mono (by omega)
  have hl (u : Point) : Light a (indicator a N (network N τ a) u) r ρ := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := near_iff.mp hi
    exact (row_le a hL u hw (by omega : r+R ≤ N) hτ).trans
      ((add_le_add (hz w (mem_cube.mpr hw)) ht).trans_eq (add_halves _))
  refine ⟨ha.well,hx,hy,?_,?_⟩
  · intro h
    apply equal_implies a hL (near_self 0 _) hx
    rw [Root.shift_zero];exact ha.support (binary a N _ _) (hl 0) h
  apply equal_implies a hL hx hy
  unfold neighbor
  rw [← Root.shift_shift];exact (ha.neighbor (binary a N _ _) (hl _) hv).symm

theorem long_nn (R : ℕ) (a : Root M) : 0 ≤ long R a :=
  M.Fresh.ge fun _ => Ledger.one_nn _

theorem speed_prob (r R : ℕ) (hρ : 0 < ρ) (M : Model) :
    M.pool (fun a => Ledger.one (¬ Speed R r ρ a)) ≤ vol r * M.pool (long R) / (ρ/2) := by
  rw [le_div_iff₀ (by positivity),← Avg.mul]
  calc
    _ ≤ M.pool fun a => ∑ u ∈ cube 0 r, long R (a.shift u) := by
      apply M.pool.mono
      intro a
      rw [Ledger.one]
      split
      next h =>
        unfold Speed at h;push Not at h
        obtain ⟨u,hu,ht⟩ := h
        rw [one_mul]
        exact ht.le.trans (single_le_sum (fun _ _ => long_nn ..) hu)
      rw [zero_mul];exact sum_nonneg fun _ _ => long_nn ..
    _ = _ := by rw [Avg.sum];simp only [pool_shift,Finset.sum_const,nsmul_eq_mul,card_real]

theorem quick (H : Fine s φ) (r : ℕ) (hρ : 0 < ρ) (he : 0 < ε) :
    ∃ R, ∀ᶠ M in φ, M.pool (fun a => Ledger.one (¬ Speed R r ρ a)) < ε := by
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one Journey.ratio_range.1.le
    Journey.ratio_range.2).pow 8).const_mul (Journey.major s 0)).const_mul (vol r)
  have hh := ht.div_const (ρ/2)
  norm_num at hh
  obtain ⟨R,hR⟩ := (hh.eventually (gt_mem_nhds he)).exists
  refine ⟨R,?_⟩
  filter_upwards [(Probe.forward H).2] with M hm
  exact (speed_prob r R hρ M).trans_lt (lt_of_le_of_lt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm R) (vol_pos _).le)
      (half_pos hρ).le) hR)

theorem common (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Shelves.Width s m k)
    (H : FieldLaw.Ordered s) (hv : near 0 v 1) (he : 0 < ε) :
    ∃ N : ℕ, ∃ τ > 0, ∀ᶠ M in together hs,
      M.pool (fun a => Ledger.one (¬ Spans m k N τ v a)) < ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨r,C,-,ρ,hρ,hr⟩ := typical hs hc hw H hp
  have hf := (joint hs H).toFine
  obtain ⟨R,hR⟩ := quick hf r hρ hp
  let N := r+R+1
  let τ := ρ/2 / vol R
  have hv' := vol_pos R
  have hτ : 0 < τ := by unfold τ;positivity
  have ht : vol R*τ ≤ ρ/2 := le_of_eq (mul_div_cancel₀ _ hv'.ne')
  refine ⟨N,τ,hτ,?_⟩
  filter_upwards [hr,hR,hf.side.eventually (eventually_gt_atTop (2*N))] with M hm hn hL
  let b (a : Root M) := Ledger.one (¬ Safe s m k r C ρ a)
  have hz : M.pool (fun a => b a + b (a.shift v) + Ledger.one (¬ Speed R r ρ a)) < ε := by
    rw [Avg.add,Avg.add,pool_shift]
    unfold b;linarith
  refine lt_of_le_of_lt (M.pool.mono fun a => ?_) hz
  unfold b
  by_cases ha : Safe s m k r C ρ a <;> by_cases hb : Safe s m k r C ρ (a.shift v) <;>
    by_cases hu : Speed R r ρ a
  · simp [Ledger.one,ha,hb,hu,spans ha hb hv hL (le_refl _) hτ ht hu]
  all_goals simp only [Ledger.one,ha,hb,hu,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
            split <;> norm_num

end Dyson.Core.Enclosure
