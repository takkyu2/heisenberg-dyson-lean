module
public import Dyson.Bloch.Wave

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Angular

variable {α : Type} [Fintype α] [DecidableEq α] {A : Op α}

theorem wt_neg {ι : Type} [Fintype ι] [DecidableEq ι] (B C : Mat ι) :
    wt B (-C) = -wt B C := by simp [wt]

theorem bias (ha : A.IsHermitian) (x y : α) :
    wt A (az y * pair x y) = wt A (az x * pair x y) := by
  rw [← wt_star ha (az y * _),star_mul,az_star,
    show star (pair x y) = pair x y from (pair_hermitian _ _).eq,az,swap_place,
    Equiv.swap_apply_right]
  rfl

def contact (A : Op α) (x y : α) := wt A (pair x y) -
  wt A (up x * dn y * pair x y) - wt A (up y * dn x * pair y x)

theorem contact_symm (A : Op α) (x y : α) : contact A y x = contact A x y := by
  unfold contact
  rw [swap_op]; ring

theorem contact_le (ha : A.IsHermitian) {x y : α} (h : x ≠ y) :
    contact A x y ≤ trExp A := by
  unfold contact
  exact (sub_le_self _ (mixed_pos h.symm ha)).trans ((sub_le_self _ (mixed_pos h ha)).trans
    (wt_unitary ha (pair_unitary _ _)))

theorem jump_dn (ha : A.IsHermitian) {x y : α} (h : x ≠ y) :
    wt A (br (jump x y) (dn x)) = contact A x y := by
  have hy : Commute (dn x) (up y) := place_commute h _ _
  have hu : up y * dn y = (1/2:ℂ) • (1:Op α) + az y := by
    have he := local_total y
    rw [local_down] at he
    have ht : (1/2:ℂ) • (1:Op α) + (1/2:ℂ) • (1:Op α) = 1 := by
      rw [← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul]
    exact add_right_cancel (b := (1/2:ℂ) • (1:Op α) - az y)
      (he.trans (ht.symm.trans (by abel)))
  have he : br (jump x y) (dn x) =
      pair x y + az y * pair x y - az x * pair x y -
        up x * dn y * pair x y - up y * dn x * pair y x := by
    rw [br,jump,mul_assoc _ (pair x y),swap_dn,← mul_assoc,Matrix.sub_mul,
      ← mul_assoc (dn x),Matrix.mul_sub,hy.eq,hu,local_down,swap_op x y,
      Matrix.sub_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.sub_mul,
      Matrix.smul_mul,one_mul]
    have ht : (1/2:ℂ) • pair x y + (1/2:ℂ) • pair x y = pair x y := by
      rw [← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul]
    linear_combination (norm := abel) ht
  rw [he,wt_sub,wt_sub,wt_sub,wt_add,bias ha,contact]; ring

theorem contact_eq (ha : A.IsHermitian) {x y : α} (h : x ≠ y) (f : α → ℝ) :
    wt A (br (br (pair x y) (wave f)) (star (wave f))) =
      (f x-f y)^2*contact A x y := by
  have he : wt A (br (jump x y) (dn y)) = -contact A x y := by
    rw [← contact_symm,← jump_dn ha h.symm,jump_swap]
    simp only [br,neg_mul,mul_neg,← neg_sub',wt_neg]
  rw [wave_swap h,br_scale,wt_scale,wave_star,br_summed,two_sum x y h]
  · rw [wt_add,br_scaled,br_scaled,wt_scale,wt_scale,jump_dn ha h,he]; ring
  · intro i hx hy; rw [br_scaled,jump_outside hx hy,smul_zero]

variable {L : ℕ} [NeZero L]

def strain (f : Site L → ℝ) := ∑ e : Edge L, (f e.1 - f (tip e))^2

theorem contact_sum {s h : ℝ} (hs : 0 ≤ s) {A : Op (Site L)} (ha : A.IsHermitian) (f : Site L → ℝ)
    (he : ∀ e : Edge L, e.1 ≠ tip e) (hA : A = torusOp L s h) :
    wt A (br (br A (wave f)) (star (wave f))) ≤
      h*wt A (modeZ f) + s*(strain f * trExp A) := by
  subst A
  let C := torusOp L s h
  have he' : br C (wave f) = (h:ℂ) • wave f +
      (s:ℂ) • ∑ e : Edge L, br (pair e.1 (tip e)) (wave f) := by
    unfold C; rw [torusOp,exponentOp,br_add,br_scale,br_scale,wave_field,br_sum]
  rw [he',br_add,br_scale,br_scale,wave_br,wt_add,wt_scale,wt_scale,br_sum,wt_sum,
    strain,Finset.sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) hs)
  rw [contact_eq ha (he e)]
  exact mul_le_mul_of_nonneg_left (contact_le ha (he e)) (sq_nonneg _)

end Dyson.Bloch
