module
public import Dyson.Core.Layer.Ensemble
public import Dyson.Core.Laplace.Moments

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}

theorem scale_top (k : ℕ) [NeZero k] : Tendsto (fun m : ℕ => k*m) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (NeZero.pos k)) tendsto_id

theorem fine [NeZero k] (hs : 0 ≤ s) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ s/((k*m:ℕ):ℝ) ∈ Set.Icc (0:ℝ) (1/4) := by
  have ht := (tendsto_const_nhds (x:=s)).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (scale_top k))
  filter_upwards [eventually_gt_atTop 0,ht.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)]
    with m hm he
  exact ⟨hm,by positivity,he⟩

theorem poisson_nn {σ : ι → Equiv.Perm α} [NeZero k] (hs : 0 ≤ s)
    {F : Memory α ι k → ℝ} (hF : ∀ u, 0 ≤ F u) : 0 ≤ poisson s σ F := by
  apply ge_of_tendsto (poisson_limit (serial_day σ) s F)
  filter_upwards [fine (k:=k) hs] with m hm
  exact (avg_const _ 0).ge.trans
    (avg_mono (normal hm.2.1 (hm.2.2.trans (by norm_num)) _) (fun _ => hF _))

def chance (s h : ℝ) (u : Room L k) :=
  clock s h (fun a => if u = a then 1 else 0)

theorem clock_sum (s h : ℝ) (F : Room L k → ℝ) :
    clock s h F = ∑ u, chance s h u * F u := by
  simp only [chance,clock,poisson,readout,mulVec,dotProduct,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,mem_univ,ite_true,Finset.sum_div,div_mul_eq_mul_div,mul_assoc]

theorem weights [NeZero k] (hs : 0 ≤ s) (h : ℝ) :
    Laplace.Weights (chance (L:=L) (k:=k) s h) := by
  constructor
  · intro u
    exact div_nonneg (poisson_nn hs fun a => mul_nonneg (phase_pos _ _).le
        (by dsimp;split <;> norm_num)) (pin_pos hs h).le
  have he := clock_const (L:=L) (k:=k) hs h 1
  rw [clock_sum] at he;simpa using he

theorem clock_mono [NeZero k] (hs : 0 ≤ s) (h : ℝ) {F G : Room L k → ℝ}
    (hf : ∀ u, F u ≤ G u) : clock s h F ≤ clock s h G := by
  rw [clock_sum,clock_sum s h G]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hf u) ((weights hs h).nonneg _)

def observe (s h : ℝ) (F : Scenario L k → ℝ) := clock s h (fun u => F u.2)

theorem observe_mono [NeZero k] (hs : 0 ≤ s) (h : ℝ) {F G : Scenario L k → ℝ}
    (hf : ∀ u, F u ≤ G u) : observe s h F ≤ observe s h G :=
  clock_mono hs h fun _ => hf _

theorem observe_sum (s h : ℝ) (F : Y → Scenario L k → ℝ) :
    observe s h (fun x => ∑ y, F y x) = ∑ y, observe s h (F y) := by
  simp only [observe,clock_sum s h,Finset.mul_sum]
  rw [sum_comm]

theorem observe_abs [NeZero k] (hs : 0 ≤ s) (h : ℝ) {F : Scenario L k → ℝ}
    (hF : ∀ x, |F x| ≤ 1) : |observe s h F| ≤ 1 := by
  rw [abs_le,← clock_const (k:=k) (L:=L) hs h 1]
  constructor
  · rw [clock_const hs,← clock_const (k:=k) (L:=L) hs h (-1)]
    exact clock_mono hs h fun _ => (abs_le.mp (hF _)).1
  exact clock_mono hs h fun _ => (abs_le.mp (hF _)).2

theorem observe_limit [NeZero k] {ρ : Bits (Edge L) → Equiv.Perm (Site L)}
    (hD : Physical ρ) (hs : 0 ≤ s) (h : ℝ) (F : Scenario L k → ℝ) :
    Tendsto (fun m : ℕ => meshMean ρ s h (k*m) (fun x => F (record x)))
      atTop (𝓝 (observe s h F)) := hD.clock_limit hs h _

end Dyson.Core.Layer
