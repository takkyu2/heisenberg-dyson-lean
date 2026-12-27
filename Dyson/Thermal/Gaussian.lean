module
public import Dyson.Thermal.Zeta

/-! The zeroth, second and fourth Gaussian moments on the positive half-line.
All tail estimates are uniform in real t ≥ 1. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
namespace Dyson.Thermal

def gauss (t : ℝ) (n : ℕ) (y : ℝ) := y^(2*n)*exp (-t*y^2)
def moment (t : ℝ) (n : ℕ) := ∫ y in Ioi (0:ℝ), gauss t n y
def short (t : ℝ) (n : ℕ) := ∫ y in (0:ℝ)..2, gauss t n y

@[fun_prop] theorem gauss_cont (t : ℝ) (n : ℕ) : Continuous (gauss t n) := by
  unfold gauss; fun_prop

theorem gauss_pos (t : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ gauss t n y := by
  unfold gauss; rw [pow_mul]; positivity

theorem moment_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    moment t n = t ^ (-(2*n+1:ℝ)/2) * (1/2) * Gamma ((2*n+1:ℝ)/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=↑(2*n:ℕ))
    (by norm_num) (by push_cast; linarith) ht
  simp only [rpow_natCast, rpow_two] at h
  push_cast at h
  exact h

theorem moment_succ {t : ℝ} (ht : 0 < t) (n : ℕ) :
    moment t (n+1) = ((2*n+1:ℝ)/(2*t))*moment t n := by
  rw [moment_eq ht, moment_eq ht]
  push_cast
  rw [show (2*((n:ℝ)+1)+1)/2 = (2*n+1:ℝ)/2+1 by ring,
    Gamma_add_one (by positivity),
    show -(2*((n:ℝ)+1)+1)/2 = -(2*n+1:ℝ)/2 + (-1) by ring,
    rpow_add ht, rpow_neg_one]
  ring

theorem moment_zero (t : ℝ) : moment t 0 = √(π/t)/2 := by
  simpa [moment, gauss] using integral_gaussian_Ioi t

theorem moment_one {t : ℝ} (ht : 0 < t) : moment t 1 = moment t 0/(2*t) := by
  rw [moment_succ ht 0]; push_cast; ring

theorem moment_two {t : ℝ} (ht : 0 < t) : moment t 2 = 3*moment t 0/(4*t^2) := by
  rw [moment_succ ht 1, moment_one ht]; push_cast; ring

theorem moment_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < moment t n := by
  induction n with
  | zero => rw [moment_zero]; positivity
  | succ n h => rw [moment_succ ht]; positivity

theorem gauss_int {t : ℝ} (ht : 0 < t) (n : ℕ) :
    IntegrableOn (gauss t n) (Ioi 0) := Integrable.of_integral_ne_zero (moment_pos ht n).ne'

theorem moment_zero_le {t : ℝ} (ht : 1 ≤ t) : moment t 0 ≤ 1 := by
  rw [moment_zero, div_le_iff₀ (by norm_num), sqrt_le_iff]
  exact ⟨by norm_num, (div_le_self pi_pos.le ht).trans (by linarith [pi_le_four])⟩

theorem moment_two_le {t : ℝ} (ht : 1 ≤ t) : moment t 2 ≤ 1/t^2 := by
  rw [moment_two (by linarith)]
  have ht' : 0 < t := by linarith
  field_simp
  linarith only [moment_zero_le ht]

theorem gaussian_tail {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : n ≤ 2) :
    |short t n - moment t n| ≤ 1/t^2 := by
  have ht' : 0 < t := by linarith
  have h₂ : Ioi (2:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have hi := gauss_int ht' n
  have he : short t n + (∫ y in Ioi (2:ℝ), gauss t n y) = moment t n := by
    unfold short moment
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set h₂),
      Ioc_union_Ioi_eq_Ioi (by norm_num)]
  rw [← he, sub_add_cancel_left, abs_neg, abs_of_nonneg (integral_nonneg (gauss_pos _ _))]
  apply le_trans _ (moment_two_le ht)
  calc
    _ ≤ ∫ y in Ioi (2:ℝ), gauss t 2 y := by
      apply setIntegral_mono_on (hi.mono_set h₂) ((gauss_int ht' 2).mono_set h₂) measurableSet_Ioi
      intro y hy; have : 1 ≤ y := le_trans (by norm_num) (le_of_lt hy)
      unfold gauss
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ this (by omega)) (exp_pos _).le
    _ ≤ moment t 2 := setIntegral_mono_set (gauss_int ht' 2)
      (Eventually.of_forall (gauss_pos _ _)) (Eventually.of_forall fun _ h => h₂ h)

end Dyson.Thermal
