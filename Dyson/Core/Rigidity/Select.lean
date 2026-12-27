module
public import Dyson.Core.Rigidity.Circle

@[expose] public section
noncomputable section
namespace Dyson.Core.Rigidity
open Finset Matrix Filter Topology Metric Set InnerProductSpace
open scoped Classical

variable {z w : ℂ} {q R r u v a b t ε C D T : ℝ} {f g : ℂ → ℂ}
open Real
variable {Ω : Type} [Fintype Ω] {X : Ω → ℂ → ℂ}

variable {l h p : ℝ}

def count (Ω : Type) [Fintype Ω] : ℝ := Fintype.card Ω

structure Data (X : Ω → ℂ → ℂ) (w : ℂ) (R l h p u : ℝ) : Prop where
  diff : ∀ i, Differentiable ℂ (X i)
  free : ∀ i z, ‖z‖ < R → X i z ≠ 0
  center : ∀ z, ‖z‖ = 1 → ∑ i, ‖X i z‖^2 ≤ count Ω * exp l
  outer : ∀ z, ‖z‖ = R → ∑ i, ‖X i z‖^2 ≤ count Ω * exp h
  point : ∑ i, ‖X i w‖^2 ≤ count Ω * exp p
  lower : count Ω * exp u ≤ ‖∑ i, X i 0 * X i w‖

def cost (f : ℂ → ℂ) (w : ℂ) (R l h p : ℝ) :=
  exp (-l)*area f 1 + exp (-h)*area f R + exp (-p)*‖f w‖^2

theorem expense (hX : Data X w R l h p u) (hR : 0 < R) :
    ∑ i, cost (X i) w R l h p ≤ 3 * count Ω := by
  have hC := fun i => (hX.diff i).continuous
  have he (x y : ℝ) (hx : x ≤ count Ω * exp y) : exp (-y)*x ≤ count Ω :=
    (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq (by
      rw [mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one])
  simp only [cost,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [he _ _ (area_sum hC zero_le_one hX.center),
    he _ _ (area_sum hC hR.le hX.outer),he _ _ hX.point]

theorem select [Nonempty Ω] (hX : Data X w R l h p u) (hR : 0 < R) (hv : log 3 ≤ v) :
    ∃ i, exp (u-v)*cost (X i) w R l h p ≤ ‖X i 0‖ * ‖X i w‖ := by
  by_contra! hn
  have hs : (∑ i, ‖X i 0 * X i w‖) < ∑ i, exp (u-v)*cost (X i) w R l h p :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by rw [norm_mul]; exact hn i
  rw [← Finset.mul_sum] at hs
  have he : 3 ≤ exp v := (log_le_iff_le_exp (by norm_num)).mp hv
  have hu := (hX.lower.trans (norm_sum_le _ _)).trans_lt hs
  apply (not_le_of_gt hu)
  refine (mul_le_mul_of_nonneg_left (expense hX hR) (exp_pos _).le).trans ?_
  have hc : 0 ≤ count Ω := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hc)
    (exp_pos (u-v)).le).trans_eq ?_
  rw [← mul_assoc,← exp_add,sub_add_cancel,mul_comm]

theorem budgets (hf : Continuous f) (hR : 0 < R)
    (he : exp (u-v)*cost f w R l h p ≤ ‖f 0‖*‖f w‖) :
    exp (u-v-l)*area f 1 ≤ ‖f 0‖*‖f w‖ ∧
    exp (u-v-h)*area f R ≤ ‖f 0‖*‖f w‖ ∧
    exp (u-v-p)*‖f w‖^2 ≤ ‖f 0‖*‖f w‖ := by
  unfold cost at he
  have h₁ := mul_nonneg (exp_pos (-l)).le (area_nonneg hf zero_le_one)
  have h₂ := mul_nonneg (exp_pos (-h)).le (area_nonneg hf hR.le)
  have h₃ := mul_nonneg (exp_pos (-p)).le (sq_nonneg ‖f w‖)
  simp only [sub_eq_add_neg (u-v),exp_add (u-v),mul_assoc]
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith only [h₂,h₃]) (exp_pos _).le) he,
    le_trans (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₃]) (exp_pos _).le) he,
    le_trans (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (exp_pos _).le) he⟩

end Dyson.Core.Rigidity
