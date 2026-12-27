module
public import Dyson.Core.Packing.Moments

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}

open Filter Topology
theorem v_one (B : ℕ) [NeZero B] : 1 ≤ (B:ℝ)^3 :=
  one_le_pow₀ (by exact_mod_cast NeZero.pos B)

theorem cost_le (B : ℕ) [NeZero B] (s ε : ℝ) (ha : 0 < a) :
    cost B s a ≤ Real.exp (a*(B:ℝ)^3*(m s+ε)^2 + a/2) +
      Real.exp (a*(B:ℝ)^3) * radiusUpper B s ε := by
  unfold cost radiusUpper
  conv_rhs => lhs; rw [← mul_one (Real.exp _), ← sphere_weight_total B s]
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have hp := sphere_weight_nonneg B s r
  have hv := v_one B
  have hv' := volume_pos B
  by_cases h : spinSquaredLaw B s r = 0
  · simp [h]
  obtain ⟨hj,hj',he⟩ := support h
  rw [div_mul_eq_mul_div]
  split
  next ht =>
    apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_right _ hp
    rw [Real.exp_le_exp,div_le_iff₀ hv',mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    nlinarith [mul_le_mul hj' (show radius r + 1 ≤ 2*(B:ℝ)^3 by linarith)
      (by linarith : 0 ≤ radius r + 1) (by positivity)]
  next ht =>
    rw [mul_zero,add_zero]
    apply mul_le_mul_of_nonneg_right _ hp
    rw [Real.exp_le_exp,div_le_iff₀ hv']
    have hu := pow_le_pow_left₀ hj (le_of_not_gt ht) 2
    nlinarith only [mul_le_mul_of_nonneg_left hu ha.le,mul_le_mul_of_nonneg_left hj' ha.le,
      congrArg (a * ·) he]

theorem cost_pos (B : ℕ) [NeZero B] (s a : ℝ) : 0 < cost B s a := by
  rw [cost_eq,avg_apply]
  have ha := torusOp_hermitian B s 0
  have hb := penalty_h B a
  exact div_pos ((trExp_pos (ha.add hb)).trans_le (golden ha hb)) (trExp_pos ha)

theorem casimir_bound (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ a > 0, ∃ d : ℝ, ∀ᶠ n in atTop,
      logZ (torusOp (side n) s 0 + penalty (side n) a) - logZ (torusOp (side n) s 0) ≤
        a*(side n:ℝ)^3*(m s+ε)^2 + d := by
  obtain ⟨D,hD,a,ha,hc⟩ := radius_upper hs hε
  refine ⟨a,ha,a/2+Real.log (1+D),?_⟩
  filter_upwards [hc] with n hn
  let v := (side n:ℝ)^3
  let t := a*v*(m s+ε)^2 + a/2
  have ht : 1 ≤ Real.exp t := Real.one_le_exp (by unfold t v; positivity)
  have hu := (cost_le (side n) s ε ha).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le))
  rw [mul_left_comm _ D,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one] at hu
  have he : cost (side n) s a ≤ Real.exp t * (1+D) :=
    hu.trans (by rw [mul_add,mul_one,mul_comm (Real.exp t)]; exact add_le_add le_rfl (le_mul_of_one_le_right hD.le ht))
  have hh := (penalty_le _ _ _).trans (Real.log_le_log (cost_pos _ _ _) he)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp] at hh
  exact hh.trans_eq (by unfold t v; ring)

end Dyson.Core.Packing
