module
public import Dyson.Thermal.Series
public import Dyson.Core.Poisson

/-! The heat kernel used in the return sums is exactly the transition
kernel of a rate-one-per-direction label, with no continuum replacement. -/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory Topology Dyson.Cubic
namespace Dyson.Thermal

def move (f : Site → ℝ) (p : Site) := six f p / 6
def discrete (n : ℕ) := move^[n] delta

theorem discrete_transform (n : ℕ) (p : Site) :
    discrete n p = Dyson.Cubic.fourier (fun k => symbol k ^ n) p := by
  induction n generalizing p with
  | zero => simp only [discrete, Function.iterate_zero_apply, pow_zero, Dyson.Cubic.fourier_one]
  | succ n ih =>
    have h := fourier_six (g := fun k => symbol k ^ n) (intCube (by fun_prop)) p
    rw [show discrete (n+1) = move (discrete n) from Function.iterate_succ_apply' _ _ _,
      funext ih, move, h]
    simp only [← pow_succ']; ring

theorem discrete_bounds (n : ℕ) (p : Site) : 0 ≤ discrete n p ∧ discrete n p ≤ 1 := by
  induction n generalizing p with
  | zero => simp only [discrete, Function.iterate_zero_apply, delta]; split <;> norm_num
  | succ n ih =>
    rw [show discrete (n+1) = move (discrete n) from Function.iterate_succ_apply' _ _ _,
      move, six]
    constructor <;> linarith only [ih (p+e₁),ih (p-e₁),ih (p+e₂),ih (p-e₂),ih (p+e₃),ih (p-e₃)]

theorem poisson_spectral (t : ℝ) (k : Wave) :
    HasSum (fun n => Clock.poisson 6 t n*symbol k^n) (spectral t k) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (6*t*symbol k)).mul_left (exp (-(6*t)))
  rw [← Real.exp_eq_exp_ℝ, ← exp_add, show -(6*t)+6*t*symbol k = -2*t*D k by
    unfold symbol D; ring] at h
  convert h using 1 <;> try rfl
  funext n
  unfold Clock.poisson; rw [mul_pow]; ring

theorem heat_poisson {t : ℝ} (ht : 0 ≤ t) (p : Site) :
    HasSum (fun n => Clock.poisson 6 t n * discrete n p) (heat t p) := by
  let F (n : ℕ) (k : Wave) := Clock.poisson 6 t n*(mode p k*symbol k^n)
  have h : HasSum (fun n => ∫ k, F n k ∂cube) (∫ k, mode p k*spectral t k ∂cube) := by
    apply hasSum_integral_of_dominated_convergence (fun n _ => Clock.poisson 6 t n)
    · intro n
      exact (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable
    · intro n
      filter_upwards with k
      have hn := Clock.poisson_nonnegative (r:=6) (by norm_num) ht n
      simp only [Real.norm_eq_abs, F, abs_mul, abs_of_nonneg hn, abs_pow]
      exact mul_le_of_le_one_right hn
        ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
          (symbol_le k))).trans (mode_abs p k))
    · exact Eventually.of_forall fun _ => (Clock.poisson_hasSum _ _).summable
    · exact integrable_const _
    · filter_upwards with k
      convert (poisson_spectral t k).mul_left (mode p k) using 1
      funext n; unfold F; ring
  convert h.div_const (π^3) using 1 <;> try rfl
  funext n
  rw [discrete_transform]
  unfold F Dyson.Cubic.fourier mean
  rw [integral_const_mul, mul_div_assoc]

theorem heat_nonnegative {t : ℝ} (ht : 0 ≤ t) (p : Site) : 0 ≤ heat t p := by
  rw [← (heat_poisson ht p).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (Clock.poisson_nonnegative (by norm_num) ht n)
    (discrete_bounds n p).1

end Dyson.Thermal
