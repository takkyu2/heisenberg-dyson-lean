module
public import Dyson.Bloch.TraceMass

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Real

def gradientSum (a : Modes L) (r : ℝ) (e : Edge L) :=
  ∑ k, exp (-r*rate a k)*slope (a.F k) e ^ 2

theorem gradient_formula (a : Modes L) (r : ℝ) (e : Edge L) :
    gradientSum a r e = 2 * torHeat L r - 2*kernel L r 0 (unitStep L e.2) := by
  have hv : kernel L r 0 (unitStep L e.2) = kernel L r e.1 (tip e) := by
    simpa [tip] using (kernel_shift r 0 (unitStep L e.2) e.1).symm
  have he : 2 * torHeat L r =
      (∑ k, exp (-r*rate a k)*(a.F k e.1)^2) +
      ∑ k, exp (-r*rate a k)*(a.F k (tip e))^2 := by rw [heat_diag,heat_diag,two_mul]
  rw [he,hv,a.heat,synth_entry,← sum_add_distrib,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by unfold rate slope; ring

theorem gradient_total (a : Modes L) (r : ℝ) :
    ∑ e, gradientSum a r e = ∑ k, exp (-r*rate a k)*rate a k := by
  unfold gradientSum
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  rfl

theorem gradient_avg (a : Modes L) (r : ℝ) (e : Edge L) :
    (L:ℝ)^3 * gradientSum a r e ≤ ∑ k, exp (-r*rate a k)*rate a k := by
  rw [← gradient_total,Fintype.sum_prod_type]
  have he : (L:ℝ)^3 * gradientSum a r e = ∑ _ : Site L, gradientSum a r e := by simp
  rw [he]
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (single_le_sum (f := fun k => gradientSum a r (i,k)) (fun k _ =>
    sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) (mem_univ e.2))
  rw [gradient_formula,gradient_formula]

theorem damp {r w : ℝ} (hr : 0 < r) :
    exp (-r*w)*w ≤ (2/r)*exp (-(r/2)*w) := by
  have hh := add_one_le_exp (r*w/2)
  have he := mul_le_mul_of_nonneg_left
    (show r*w/2 ≤ exp (r*w/2) by linarith) (exp_pos (-r*w)).le
  rw [← exp_add,show -r*w+r*w/2= -(r/2)*w by ring] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  linarith

theorem gradient_bound (a : Modes L) {r : ℝ} (hr : 0 < r) (e : Edge L) :
    gradientSum a r e ≤ 2/r*torHeat L (r/2) := by
  apply le_of_mul_le_mul_left _ (volume_pos L)
  apply (gradient_avg a r e).trans
  rw [mul_left_comm,← a.sum,Finset.mul_sum]
  exact sum_le_sum fun k _ => damp hr

theorem mask_bound (a : Modes L) {t u : ℝ} (h : Band t u) (k : Site L) :
    (cut a t u k)^2 ≤ exp 1 * exp (-(t/u)*rate a k) := by
  rw [cut,← exp_add]
  split
  next he =>
    rw [one_pow,one_le_exp_iff,neg_mul,← mul_div_right_comm]
    linarith [(div_le_one h.pos).mpr he]
  next => rw [zero_pow (by decide)]; exact (exp_pos _).le

def sharp (a : Modes L) (t u : ℝ) (e : Edge L) (x : Site L) :=
  ∑ k, cut a t u k * slope (a.F k) e * a.F k x

theorem slope_smooth (a : Modes L) (t u : ℝ) (f : Site L → ℝ) (e : Edge L) :
    slope (smooth a t u f) e = ∑ x, sharp a t u e x * f x := by
  simp only [smooth,polish,slope,← sum_sub_distrib,coeff,sharp,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun x k =>
    cut a t u k * (a.F k e.1-a.F k (tip e)) * a.F k x * f x)]
  exact sum_congr rfl fun _ _ => by
    exact sum_congr rfl fun _ _ => by ring

def gradRate (L : ℕ) [NeZero L] (t u : ℝ) :=
  vol 120 * (exp 1 * (2/(t/u)*torHeat L (t/u/2)))

theorem grad_pos {t u : ℝ} (h : Band t u) (L : ℕ) [NeZero L] :
    0 ≤ gradRate L t u := by
  have := torHeat_pos L (t/u/2)
  have := h.pos; have := h.time; have := vol_pos 120; unfold gradRate; positivity

theorem smooth_bound (a : Modes L) {t u : ℝ} (h : Band t u) (B : Finset (Site L))
    {U : RM (Site L)} (hu : Ortho U) (e : Edge L) :
    ∑ i, slope (smooth a t u (raised B (U i))) e ^ 2 ≤ gradRate L t u := by
  simp only [slope_smooth]
  apply (hu.repeat_bound B (sharp a t u e)).trans
  apply mul_le_mul_of_nonneg_left _ (vol_pos _).le
  have he := a.onb.transpose.parseval (fun k => cut a t u k * slope (a.F k) e)
  simp only [transpose_apply,mul_comm (a.F _ _)] at he
  simp only [sharp,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gradient_bound a (div_pos h.time h.pos) e)
    (exp_pos _).le)
  rw [gradientSum,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mask_bound a h k) (sq_nonneg _)

end Dyson.Bloch
