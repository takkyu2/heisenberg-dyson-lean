module
public import Dyson.Core.Mass.Short

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}

theorem moment_eq (p : Site L → ι) (s l : ℝ) (r k : ℕ) :
    moment p s r k l = ∑ π, tilt r l π * ∑ σ, both s π σ * localMoment p k σ := by
  simp only [moment,localMoment,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro π _
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun i _ => by ring

theorem bad_le (hs : 0 ≤ s) (hl : 0 ≤ l) (p : Site L → ι) (η : ℝ) (r : ℕ) :
    (∑ π, tilt r l π * ∑ σ, both s π σ * bad p η σ) ≤ risk p s η := by
  refine (sum_le_sum fun π _ => mul_le_of_le_one_left (sum_nonneg fun σ _ =>
    mul_nonneg (both_pos hs π σ) (by unfold bad; split <;> norm_num)) (tilt_bounds hl r π).2).trans ?_
  rw [sum_comm,risk,Dyson.Core.prob,tsum_fintype]
  refine le_of_eq (sum_congr rfl fun σ _ => ?_)
  rw [← Finset.sum_mul,both_col hs]
  simp only [Set.indicator,Set.mem_setOf_eq,bad,mul_ite,mul_zero,mul_one]

theorem upper (hp : Frame R p) (hs : 0 ≤ s) (hu : 0 < u) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hη : 0 ≤ η) (r k : ℕ) :
    moment p s r k l ≤ (L:ℝ)^3 *
      (tilted L s r l * (t^k + r / (u^2 * (L:ℝ)^3) + k*η) +
        Real.exp (-l*(2*t-1-u)) + risk p s η) := by
  have hh (π : Perm (Site L)) :
      tilt r l π * (∑ σ, both s π σ * localMoment p k σ) ≤
      (L:ℝ)^3 * (base s π * tilt r l π * (t^k + r / (u^2 * (L:ℝ)^3) + k*η) +
        base s π * Real.exp (-l*(2*t-1-u)) + tilt r l π * ∑ σ, both s π σ * bad p η σ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (moment_point hp hη k σ) (both_pos hs π σ)) (tilt_pos _ _ _).le) ?_
    simp only [mul_left_comm (both _ _ _) ((L:ℝ)^3),← Finset.mul_sum,mul_add,sum_add_distrib,
      ← Finset.sum_mul,both_row]
    linarith only [mul_le_mul_of_nonneg_left (fraction_conditional hs hu ht hl r k π) (volume_pos L).le]
  rw [moment_eq]
  refine (sum_le_sum fun π _ => hh π).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    base_total L hs,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (bad_le hs hl p η r)) (volume_pos L).le

end Dyson.Core.Mass
