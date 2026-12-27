module
public import Dyson.Collision.Major

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}

theorem line_bound (ht : 1 ≤ t) : oneD t ≤ 5/√t := by
  have hp : 1 ≤ √π := one_le_sqrt.mpr (by linarith only [pi_gt_three])
  have h : 0 < t := by linarith
  have h₁ : leading t ≤ 1/√t := by
    rw [lead_sqrt h]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have h₂ := (div_le_self (show 0 ≤ leading t by rw [lead_sqrt h];positivity)
    (show 1 ≤ 16*t by linarith))
  have h₃ : 3/t^2 ≤ 3/√t := by
    have hs : √t ≤ t := by nlinarith [sq_sqrt h.le]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  linarith only [(abs_le.mp (oneD_error ht)).2,h₁,h₂,h₃,
    show 5/√t = 2*(1/√t)+3/√t by ring]

theorem return_bound (ht : 1 ≤ t) : t * heat t 0 ≤ 125/√t := by
  have hp : 0 < t := by linarith
  rw [heat_origin]
  have he := pow_le_pow_left₀ (oneD_nonneg t) (line_bound ht) 3
  refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
  rw [div_pow,pow_succ (√t),sq_sqrt hp.le]
  field_simp
  norm_num

def damp (t : ℝ) (k : Wave) := spectral t k * kernel k
def tail (t : ℝ) := mean (damp t)

theorem damp_int (ht : 0 ≤ t) : Integrable (damp t) cube := by
  apply kernel_int.bdd_mul (c:=(1:ℝ)) (by fun_prop)
  filter_upwards with k
  rw [Real.norm_eq_abs,abs_of_nonneg (spec_nn _ _)]
  exact spec_le ht k

theorem damp_zero : damp 0 = kernel := by funext k;simp [damp,spectral]

theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  have he : Tendsto (fun t => ∫ k, damp t k ∂cube) atTop (𝓝 (∫ _k, (0:ℝ) ∂cube)) := by
    refine tendsto_integral_filter_of_dominated_convergence kernel
      ((eventually_ge_atTop 0).mono fun t ht => (damp_int ht).aestronglyMeasurable)
      ?_ kernel_int ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      filter_upwards with k
      rw [Real.norm_eq_abs,damp,abs_of_nonneg (mul_nonneg (spec_nn _ _) (ker_nn _))]
      exact mul_le_of_le_one_left (ker_nn k) (spec_le ht k)
    filter_upwards [D_ae] with k hk
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (by linarith : -2*D k < 0))
    simpa only [Function.comp_def,id_eq,zero_mul,damp,spectral,show ∀ t, -2*t*D k = t*(-2*D k) from fun _ => by ring]
      using h.mul_const (kernel k)
  unfold tail mean;simpa using he.div_const (π^3)

theorem tail_decrease (ht : 1 ≤ t) :
    tail t - 1500/√t ≤ tail (4*t) - 1500/√(4*t) := by
  have hp : 0 < t := by linarith
  have hd : tail t - tail (4*t) ≤ 6*t * heat t 0 := by
    rw [tail,tail,← mean_minus (damp_int hp.le) (damp_int (by positivity))]
    simp only [heat,Dyson.Cubic.fourier,mode_zero,one_mul,← mean_scale]
    apply mean_le ((damp_int hp.le).sub (damp_int (by positivity))) (intCube (by fun_prop))
    filter_upwards [D_ae] with k hk
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-6*t*D k)) (spec_nn t k)
    simp only [spectral,← Real.exp_add,show -6*t*D k + -2*t*D k = -2*(4*t)*D k by ring] at he
    simp only [Pi.sub_apply,damp,kernel,spectral,mul_one_div]
    rw [← sub_div,div_le_iff₀ hk]
    linarith only [he]
  rw [sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num]
  have he : 1500/(2*√t) = 750/√t := by ring
  rw [he];linarith only [hd,return_bound ht,show 1500/√t = 750/√t+6*(125/√t) by ring]

theorem tail_bound (ht : 1 ≤ t) : tail t ≤ 1500/√t := by
  let b (n : ℕ) := (4:ℝ)^n*t
  have hb : Tendsto b atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const (by linarith)
  have h := (tail_zero.comp hb).sub (tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp hb) (a:=(1500:ℝ)))
  rw [sub_zero] at h
  apply sub_nonpos.mp;apply ge_of_tendsto' h
  intro n
  change _ ≤ tail (b n) - 1500/√(b n)
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [show b (n+1) = 4*b n by unfold b;rw [pow_succ];ring]
    exact ih.trans (tail_decrease (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ht))

end Dyson.Collision
