module
public import Mathlib

/-! Scalar clock weights, normalized and integrated in continuous time.
Only the count and the ordered marks matter for time-independent bonds. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
namespace Dyson.Clock

def poisson (r t : ℝ) (n : ℕ) : ℝ := exp (-(r*t))*((r*t)^n/n.factorial)

theorem poisson_nonnegative {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ poisson r t n := by unfold poisson; positivity

theorem poisson_hasSum (r t : ℝ) : HasSum (poisson r t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r*t)).mul_left (exp (-(r*t)))
  rw [← Real.exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero] at h
  exact h

theorem poisson_zero_time (r : ℝ) (n : ℕ) :
    poisson r 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [poisson]

theorem poisson_integral {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ t in Ioi (0:ℝ), poisson r t n = 1/r := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) hr
  rw [Gamma_nat_eq_factorial, rpow_add (by positivity), rpow_one,
    rpow_natCast] at h
  simp_rw [add_sub_cancel_right, rpow_natCast] at h
  have he : (fun t => poisson r t n) =
      fun t => (r^n/n.factorial) * (t^n * exp (-(r*t))) := by
    funext t
    unfold poisson; rw [mul_pow]; ring
  rw [he, integral_const_mul, h, div_pow, one_pow]
  have hfac : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem poisson_integrable {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun t => poisson r t n) (Ioi 0) :=
  Integrable.of_integral_ne_zero ((poisson_integral hr n).trans_ne (by positivity))

theorem poisson_mix {r : ℝ} (hr : 0 < r) {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hs : Summable fun n => (1/r)*a n) :
    ∫ t in Ioi (0:ℝ), ∑' n, poisson r t n*a n = ∑' n, (1/r)*a n := by
  have hI (n : ℕ) :
      Integrable (fun t => poisson r t n*a n) (volume.restrict (Ioi 0)) :=
    (poisson_integrable hr n).mul_const _
  have hnorm : Summable fun n =>
      ∫ t in Ioi (0:ℝ), ‖poisson r t n * a n‖ := by
    apply hs.congr
    intro n
    have he : (fun t => ‖poisson r t n * a n‖) =ᵐ[volume.restrict (Ioi 0)]
        (fun t => poisson r t n * a n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poisson_nonnegative hr.le
        (le_of_lt ht) n) (ha n))]
    rw [integral_congr_ae he, integral_mul_const, poisson_integral hr]
  rw [← integral_tsum_of_summable_integral_norm hI hnorm]
  apply tsum_congr
  intro n; rw [integral_mul_const, poisson_integral hr]

end Dyson.Clock
