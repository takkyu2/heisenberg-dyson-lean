module
public import Dyson.Thermal.Gaussian

/-! y = 2 sin(k/2) turns the dispersion into y². Rather than divide by
the vanishing Jacobian, bound the two residuals before changing variables. -/

@[expose] public section
noncomputable section
open Real Set
namespace Dyson.Thermal

def coord (k : ℝ) := 2*sin (k/2)
def jac (k : ℝ) := cos (k/2)
def line (t k : ℝ) := exp (-2*t*(1-cos k))
def diffLine (t k : ℝ) := (1-cos k)*line t k
def pull (t : ℝ) (n : ℕ) (k : ℝ) := gauss t n (coord k) * jac k

@[fun_prop] theorem coord_cont : Continuous coord := by unfold coord; fun_prop
@[fun_prop] theorem jac_cont : Continuous jac := by unfold jac; fun_prop
@[fun_prop] theorem line_cont (t : ℝ) : Continuous (line t) := by unfold line; fun_prop
@[fun_prop] theorem diffLine_cont (t : ℝ) : Continuous (diffLine t) := by unfold diffLine; fun_prop
@[fun_prop] theorem pull_cont (t : ℝ) (n : ℕ) : Continuous (pull t n) := by unfold pull; fun_prop

theorem coord_sq (k : ℝ) : coord k ^ 2 = 4*(1 - jac k ^ 2) := by
  unfold coord jac; nlinarith only [sin_sq_add_cos_sq (k/2)]

theorem dispersion (k : ℝ) : 1-cos k = coord k ^ 2 / 2 := by
  have h := cos_two_mul (k/2)
  rw [mul_div_cancel₀ k (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [coord_sq]; unfold jac
  linarith only [h]

theorem jac_unit {k : ℝ} (hk : k ∈ Icc 0 π) : 0 ≤ jac k ∧ jac k ≤ 1 := by
  exact ⟨cos_nonneg_of_mem_Icc (by constructor <;> linarith [hk.1,hk.2,pi_pos]),
    cos_le_one _⟩

theorem pull_short (t : ℝ) (n : ℕ) :
    (∫ k in (0:ℝ)..π, pull t n k) = short t n := by
  have h (k : ℝ) (_ : k ∈ uIcc 0 π) : HasDerivAt coord (jac k) k := by
    unfold coord jac
    convert (((hasDerivAt_id' k).div_const 2).sin.const_mul 2) using 1
    ring
  have he := intervalIntegral.integral_comp_mul_deriv h jac_cont.continuousOn (gauss_cont t n)
  rw [show coord 0 = 0 by simp [coord], show coord π = 2 by simp [coord]] at he
  exact he

theorem point_gauss {t : ℝ} (ht : 0 < t) (y : ℝ) :
    y^4 * exp (-t*y^2) ≤ 2/t^2 := by
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have h := pow_div_factorial_le_exp (t*y^2) (by positivity) 2
  norm_num at h
  linarith only [h]

theorem jac_errors {k : ℝ} (hk : k ∈ Icc 0 π) :
    |1 - (1 + coord k ^ 2 / 8)*jac k| ≤ coord k ^ 4 ∧
    |coord k ^ 2/2*(1-jac k)| ≤ coord k ^ 4 := by
  obtain ⟨hc,hc'⟩ := jac_unit hk
  have hd : 0 ≤ 1-jac k := by linarith
  have h1 : 1 - (1 + coord k ^ 2/8)*jac k = (1-jac k)^2*((2+jac k)/2) := by
    rw [coord_sq]; ring
  have h2 : coord k^2/2*(1-jac k) = (1-jac k)^2*(2*(1+jac k)) := by
    rw [coord_sq]; ring
  have h4 : coord k^4 = (1-jac k)^2*(16*(1+jac k)^2) := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, coord_sq]; ring
  rw [h1,h2,h4,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (sq_nonneg _) <;> nlinarith

theorem line_errors {t k : ℝ} (ht : 0 < t) (hk : k ∈ Icc 0 π) :
    |line t k - (pull t 0 k + (1/8:ℝ)*pull t 1 k)| ≤ 2/t^2 ∧
    |diffLine t k - (1/2:ℝ)*pull t 1 k| ≤ 2/t^2 := by
  have hl : line t k = exp (-t*coord k^2) := by
    unfold line; rw [dispersion]; congr 1; ring
  have he : line t k - (pull t 0 k + (1/8:ℝ)*pull t 1 k) =
      (1-(1+coord k^2/8)*jac k)*exp (-t*coord k^2) := by
    rw [hl]; unfold pull gauss; ring
  have hf : diffLine t k - (1/2:ℝ)*pull t 1 k =
      (coord k ^ 2/2*(1-jac k))*exp (-t*coord k^2) := by
    unfold diffLine; rw [dispersion,hl]; unfold pull gauss; ring
  rw [he,hf,abs_mul,abs_mul _ (exp _),abs_of_pos (exp_pos _)]
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (jac_errors hk).1 (exp_pos _).le)
    (point_gauss ht _), le_trans (mul_le_mul_of_nonneg_right (jac_errors hk).2
      (exp_pos _).le) (point_gauss ht _)⟩

end Dyson.Thermal
