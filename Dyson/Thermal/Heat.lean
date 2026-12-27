module
public import Dyson.Thermal.CubeError
public import Dyson.Thermal.Coefficients
public import Dyson.Scattering.Green

/-! Three-dimensional continuous-time lattice heat kernel at rate one
per bond. Both observables are defined before any approximation. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Dyson.Cubic
namespace Dyson.Thermal

def spectral (t : ℝ) (k : Wave) := exp (-2*t*D k)
def heat (t : ℝ) := Dyson.Cubic.fourier (spectral t)
def gap (t : ℝ) := heat t 0 - heat t e₁

@[fun_prop] theorem spectral_cont (t : ℝ) : Continuous (spectral t) := by
  unfold spectral D; fun_prop

theorem mean_sep (f g h : ℝ → ℝ) :
    mean (fun k => f k.1 * (g k.2.1 * h k.2.2)) =
    (∫ y in (0:ℝ)..π, f y)/π * ((∫ y in (0:ℝ)..π, g y)/π * ((∫ y in (0:ℝ)..π, h y)/π)) := by
  unfold mean cube
  rw [integral_prod_mul f (fun y : ℝ × ℝ => g y.1*h y.2), integral_prod_mul g h,
    intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_of_le pi_pos.le]
  unfold arc; ring

theorem spectral_prod (t : ℝ) (k : Wave) :
    spectral t k = line t k.1 * (line t k.2.1 * line t k.2.2) := by
  unfold spectral D S X Y Z line
  rw [← exp_add, ← exp_add]
  congr 1; ring

theorem heat_origin (t : ℝ) : heat t 0 = oneD t ^ 3 := by
  simp only [heat, Dyson.Cubic.fourier, mode_zero, one_mul, spectral_prod]
  rw [mean_sep]; unfold oneD; ring

theorem gap_prod (t : ℝ) : gap t = oneD t ^ 2 * oneGap t := by
  unfold gap heat Dyson.Cubic.fourier
  rw [← mean_sub (by fun_prop) (by fun_prop)]
  have h : (fun k => mode 0 k*spectral t k - mode e₁ k*spectral t k) =
      fun k => diffLine t k.1*(line t k.2.1*line t k.2.2) := by
    funext k; rw [mode_zero, mode_e₁, spectral_prod]
    unfold X diffLine; ring
  rw [h, mean_sep]; unfold oneD oneGap; ring

theorem heat_origin_nonneg (t : ℝ) : 0 ≤ heat t 0 := by
  rw [heat_origin]; exact pow_nonneg (oneD_nonneg _) _
theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := by
  rw [gap_prod]; exact mul_nonneg (sq_nonneg _) (oneGap_nonneg _)

theorem leading_cube {t : ℝ} (ht : 0 < t) :
    leading t ^ 3 = 1/phaseVolume * (1/t^(3/2:ℝ)) := by
  rw [lead_sqrt ht, phaseVolume, pow_three ht, pow_three (by positivity),
    sqrt_mul (by norm_num), show √(4:ℝ) = 2 by norm_num]
  have h₁ : √π ^ 3 = π*√π := by rw [pow_succ, sq_sqrt pi_pos.le]
  have h₂ : √t ^ 3 = t*√t := by rw [pow_succ, sq_sqrt ht.le]
  rw [div_pow, one_pow, mul_pow, mul_pow, h₁, h₂]; ring

theorem heat_error {t : ℝ} (ht : 1 ≤ t) :
    |heat t 0 - (1/phaseVolume * (1/t^(3/2:ℝ)) + (3/16)/phaseVolume * (1/t^(5/2:ℝ)))|
    ≤ 121/t^3 := by
  have ht' : 0 < t := by linarith
  rw [heat_origin, ← leading_cube ht']
  have h : (3/16)/phaseVolume * (1/t^(5/2:ℝ)) = 3/16*leading t^3/t := by
    rw [leading_cube ht', show (5/2:ℝ) = 3/2+1 by norm_num, rpow_add_one ht'.ne']
    ring
  rw [h]
  exact (line_products ht).1

theorem gap_error {t : ℝ} (ht : 1 ≤ t) :
    |gap t - (1/4)/phaseVolume * (1/t^(5/2:ℝ))| ≤ 81/t^3 := by
  have ht' : 0 < t := by linarith
  rw [gap_prod]
  have h : (1/4)/phaseVolume * (1/t^(5/2:ℝ)) = leading t ^ 3/(4*t) := by
    rw [leading_cube ht', show (5/2:ℝ) = 3/2+1 by norm_num, rpow_add_one ht'.ne']
    ring
  rw [h]
  exact (line_products ht).2

end Dyson.Thermal
