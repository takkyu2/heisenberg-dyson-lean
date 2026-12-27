module
public import Dyson.Thermal.Line

/-! Algebraic control of the products. q = 1/√t. The estimates here
do not discard the correction from the lattice dispersion. -/

@[expose] public section
noncomputable section
open Real
namespace Dyson.Thermal

theorem product_error {q a u v : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ q) (hu : 0 ≤ u)
    (h₁ : |u - (a + a*q^2/16)| ≤ 3*q^4)
    (h₂ : |v - a*q^2/4| ≤ 3*q^4) :
    |u^3 - (a^3 + 3/16*a^3*q^2)| ≤ 121*q^6 ∧
    |u^2*v - a^3*q^2/4| ≤ 81*q^6 := by
  have e₁ : |u-a| ≤ 4*q^3 := by
    rw [abs_le]
    have h₃ := pow_le_pow_of_le_one hq hq' (show 3 ≤ 4 by decide)
    constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2, h₃,
      mul_le_mul_of_nonneg_right ha' (sq_nonneg q), mul_nonneg ha (sq_nonneg q),
      show 0 ≤ q^3 by positivity]
  have e₂ : u ≤ 5*q := by
    linarith only [(abs_le.mp e₁).2,ha',pow_le_of_le_one hq hq' (by decide : (3:ℕ) ≠ 0)]
  have h₇ := pow_le_pow_of_le_one hq hq' (show 6 ≤ 7 by decide)
  constructor
  · rw [show u^3 - (a^3 + 3/16*a^3*q^2) =
        3*a^2*(u-(a+a*q^2/16)) + (u-a)^2*(u+2*a) by ring]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*a^2), abs_mul,
      abs_pow, abs_of_nonneg (by positivity : 0 ≤ u+2*a)]
    calc
      _ ≤ 3*q^2*(3*q^4) + (4*q^3)^2*(5*q+2*q) := by gcongr
      _ ≤ 121*q^6 := by linarith only [h₇]
  · rw [show u^2*v - a^3*q^2/4 = u^2*(v-a*q^2/4) + (u-a)*(u+a)*(a*q^2/4) by ring]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ u+a), abs_of_nonneg (by positivity : 0 ≤ a*q^2/4)]
    calc
      _ ≤ (5*q)^2*(3*q^4) + (4*q^3)*(5*q+q)*(q*q^2/4) := by gcongr
      _ ≤ 81*q^6 := by linarith only [h₇]

theorem lead_sqrt {t : ℝ} (ht : 0 < t) :
    leading t = 1/(2*√π*√t) := by
  rw [leading, moment_zero, sqrt_div pi_pos.le]
  have h : 0 < √π := by positivity
  field_simp
  nlinarith only [sq_sqrt pi_pos.le]

theorem line_products {t : ℝ} (ht : 1 ≤ t) :
    |oneD t ^ 3 - (leading t ^ 3 + 3/16*leading t ^ 3/t)| ≤ 121/t^3 ∧
    |oneD t ^ 2*oneGap t - leading t ^ 3/(4*t)| ≤ 81/t^3 := by
  have ht' : 0 < t := by linarith
  let q := 1/√t
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := div_le_one_of_le₀ (one_le_sqrt.mpr ht) (by positivity)
  have ha : 0 ≤ leading t := div_nonneg (moment_pos ht' _).le pi_pos.le
  have ha' : leading t ≤ q := by
    rw [lead_sqrt ht']; unfold q
    have hp : 1 ≤ √π := one_le_sqrt.mpr (by linarith only [pi_gt_three])
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith only [hp]))
  have he : q^2 = 1/t := by unfold q; rw [div_pow, one_pow, sq_sqrt ht'.le]
  have h₄ : q^4 = 1/t^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,he,div_pow,one_pow]
  have h₆ : q^6 = 1/t^3 := by rw [show (6:ℕ) = 2*3 by decide,pow_mul,he,div_pow,one_pow]
  have h₁ : |oneD t - (leading t + leading t*q^2/16)| ≤ 3*q^4 := by
    rw [he,h₄, show leading t*(1/t)/16=leading t/(16*t) by ring,
      show (3:ℝ)*(1/t^2)=3/t^2 by ring]
    exact oneD_error ht
  have h₂ : |oneGap t - leading t*q^2/4| ≤ 3*q^4 := by
    rw [he,h₄, show leading t*(1/t)/4=leading t/(4*t) by ring,
      show (3:ℝ)*(1/t^2)=3/t^2 by ring]
    exact oneGap_error ht
  have h := product_error hq hq' ha ha' (oneD_nonneg t) h₁ h₂
  rw [h₆,he] at h
  convert h using 3 <;> ring

end Dyson.Thermal
