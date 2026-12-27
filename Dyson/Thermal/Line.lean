module
public import Dyson.Thermal.Dispersion

/-! One-dimensional return and one-bond difference, with explicit remainders. -/

@[expose] public section
noncomputable section
open Real Set
namespace Dyson.Thermal

def oneD (t : ℝ) := (∫ k in (0:ℝ)..π, line t k) / π
def oneGap (t : ℝ) := (∫ k in (0:ℝ)..π, diffLine t k) / π
def leading (t : ℝ) := moment t 0/π

theorem oneD_nonneg (t : ℝ) : 0 ≤ oneD t := by
  unfold oneD line
  exact div_nonneg (intervalIntegral.integral_nonneg pi_pos.le (fun _ _ => (exp_pos _).le)) pi_pos.le

theorem oneGap_nonneg (t : ℝ) : 0 ≤ oneGap t := by
  unfold oneGap diffLine line
  exact div_nonneg (intervalIntegral.integral_nonneg pi_pos.le
    (fun k _ => mul_nonneg (sub_nonneg.mpr (cos_le_one k)) (exp_pos _).le)) pi_pos.le

private theorem int_error {t : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k ∈ Icc 0 π, |f k - g k| ≤ 2/t^2) :
    |(∫ k in (0:ℝ)..π, f k) - (∫ k in (0:ℝ)..π, g k)| ≤ 2/t^2*π := by
  have he : ∀ k ∈ uIoc (0:ℝ) π, ‖f k - g k‖ ≤ 2/t^2 := by
    rw [uIoc_of_le pi_pos.le]
    exact fun k hk => by rw [Real.norm_eq_abs]; exact h k (Ioc_subset_Icc_self hk)
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos] using
    intervalIntegral.norm_integral_le_of_norm_le_const he

theorem oneD_error {t : ℝ} (ht : 1 ≤ t) :
    |oneD t - (leading t + leading t/(16*t))| ≤ 3/t^2 := by
  have ht' : 0 < t := by linarith
  have h := int_error (line_cont t)
    (g := fun k => pull t 0 k + (1/8:ℝ)*pull t 1 k) (by fun_prop)
    (fun _ hk => (line_errors ht' hk).1)
  rw [intervalIntegral.integral_add ((pull_cont t 0).intervalIntegrable _ _)
      ((show Continuous (fun k => (1/8:ℝ)*pull t 1 k) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, pull_short, pull_short] at h
  have h₀ := abs_le.mp (gaussian_tail ht (show 0 ≤ 2 by decide))
  have h₁ := abs_le.mp (gaussian_tail ht (show 1 ≤ 2 by decide))
  rw [moment_one ht'] at h₁
  have hp := mul_le_mul_of_nonneg_right pi_gt_three.le (show 0 ≤ 1/t^2 by positivity)
  unfold oneD leading
  rw [show (moment t 0/π + moment t 0/π/(16*t)) =
    (moment t 0 + moment t 0/(16*t))/π by ring, ← sub_div, abs_div, abs_of_pos pi_pos,
    div_le_iff₀ pi_pos]
  rw [abs_le]
  have hpos : 0 ≤ 1/t^2 := by positivity
  replace h := abs_le.mp h
  simp only [div_eq_mul_inv, mul_inv_rev] at *
  constructor <;> linarith

theorem oneGap_error {t : ℝ} (ht : 1 ≤ t) :
    |oneGap t - leading t/(4*t)| ≤ 3/t^2 := by
  have ht' : 0 < t := by linarith
  have h := int_error (diffLine_cont t)
    (g := fun k => (1/2:ℝ)*pull t 1 k) (by fun_prop) (fun _ hk => (line_errors ht' hk).2)
  rw [intervalIntegral.integral_const_mul, pull_short] at h
  have h₁ := abs_le.mp (gaussian_tail ht (show 1 ≤ 2 by decide))
  rw [moment_one ht'] at h₁
  have hp := mul_le_mul_of_nonneg_right pi_gt_three.le (show 0 ≤ 1/t^2 by positivity)
  unfold oneGap leading
  rw [show moment t 0/π/(4*t) = moment t 0/(4*t)/π by ring, ← sub_div, abs_div,
    abs_of_pos pi_pos, div_le_iff₀ pi_pos, abs_le]
  have hpos : 0 ≤ 1/t^2 := by positivity
  replace h := abs_le.mp h
  simp only [div_eq_mul_inv, mul_inv_rev] at *
  constructor <;> linarith

end Dyson.Thermal
