module
public import Dyson.Scattering.Fourier

/-! Free Green function. The Fourier power of degree n has finite support;
a dominated tail estimate then proves decay without pointwise asymptotics. -/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
namespace Dyson.Cubic

def kernel (k : Wave) : ℝ := 1 / D k
def green := fourier kernel

theorem D_ae : ∀ᵐ k ∂cube, 0 < D k := by
  filter_upwards [symbol_ae] with k hk
  have h := (abs_lt.mp hk).2
  unfold D; unfold symbol at h; linarith

theorem kernel_int : Integrable kernel cube := integrable_invD

theorem shift_add (v : Site) : Tendsto (fun p : Site => p+v) cofinite cofinite :=
  Function.Injective.tendsto_cofinite fun _ _ h => add_right_cancel h

theorem shift_sub (v : Site) : Tendsto (fun p : Site => p-v) cofinite cofinite :=
  Function.Injective.tendsto_cofinite fun _ _ h => by
    simpa only [sub_add_cancel] using congrArg (fun y => y+v) h

theorem fourier_finite (n : ℕ) :
    ∀ᶠ p in cofinite, fourier (fun k => symbol k^n) p = 0 := by
  induction n with
  | zero =>
    filter_upwards [eventually_cofinite_ne (0 : Site)] with p hp
    simp only [pow_zero, fourier_one, delta, ite_eq_right hp]
  | succ n ih =>
    filter_upwards [(shift_add e₁).eventually ih, (shift_sub e₁).eventually ih,
      (shift_add e₂).eventually ih, (shift_sub e₂).eventually ih,
      (shift_add e₃).eventually ih, (shift_sub e₃).eventually ih] with p ha hb hc hd he hf
    have h := fourier_six (g := fun k => symbol k ^ n) (intCube (by fun_prop)) p
    unfold six at h
    simp only [ha, hb, hc, hd, he, hf, add_zero, ← pow_succ'] at h
    linarith only [h]

def rest (n : ℕ) (k : Wave) := symbol k ^ n * kernel k

theorem rest_int (n : ℕ) : Integrable (rest n) cube := by
  apply kernel_int.bdd_mul (c := (1:ℝ)) (by fun_prop)
  filter_upwards with k
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (symbol_le k)

theorem fourier_step (n : ℕ) (p : Site) :
    fourier (rest n) p - fourier (rest (n+1)) p =
    (1/3:ℝ) * fourier (fun k => symbol k ^ n) p := by
  unfold fourier
  rw [← mean_minus (mode_int p (rest_int n)) (mode_int p (rest_int (n+1))), ← mean_scale]
  apply mean_congr
  filter_upwards [D_ae] with k hk
  unfold rest kernel
  rw [pow_succ]
  have hd : symbol k = 1 - D k / 3 := by unfold D symbol; ring
  rw [hd]
  field_simp
  ring

theorem fourier_rest (n : ℕ) :
    ∀ᶠ p in cofinite, green p = fourier (rest n) p := by
  induction n with
  | zero =>
    have h : rest 0 = kernel := by ext; simp [rest]
    exact Eventually.of_forall fun p => by rw [h]; rfl
  | succ n ih =>
    filter_upwards [ih, fourier_finite n] with p hp hq
    have h := fourier_step n p
    rw [hq, mul_zero] at h
    exact hp.trans (sub_eq_zero.mp h)

theorem rest_decay : Tendsto (fun n => mean (fun k => |rest n k|)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ k, |rest n k| ∂cube) atTop (𝓝 (∫ _k, (0:ℝ) ∂cube)) := by
    refine tendsto_integral_of_dominated_convergence (fun k => |kernel k|)
      (fun n => (rest_int n).abs.aestronglyMeasurable) kernel_int.abs ?_ ?_
    · intro n
      filter_upwards with k
      simp only [Real.norm_eq_abs, abs_abs, rest, abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (symbol_le k))
    · filter_upwards [symbol_ae] with k hk
      simpa [rest] using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hk).mul_const
        (kernel k)).abs
  simpa [mean] using h.div_const (π^3)

theorem green_decay : Tendsto green cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := (rest_decay.eventually (gt_mem_nhds hε)).exists
  filter_upwards [fourier_rest n] with p hp
  rw [hp, Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ hn
  unfold fourier mean
  rw [abs_div, abs_of_pos (show 0 < π^3 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono (mode_int p (rest_int n)).abs (rest_int n).abs
  intro k
  simp only [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mode_abs p k)

theorem green_free (p : Site) : free green p = 4 * delta p := by
  have h := fourier_step 0 p
  have he : rest 0 = kernel := by ext; simp [rest]
  have hf : rest 1 = fun k => symbol k * kernel k := by ext; simp [rest]
  simp only [he, hf, pow_zero, fourier_one] at h
  unfold free green
  rw [fourier_six kernel_int]
  linarith only [h]

@[simp] theorem green_neg (p : Site) : green (-p) = green p := by
  simp only [green, fourier, mode_neg]
@[simp] theorem green_zero : green 0 = watson := by
  simp only [green, fourier, mode_zero, one_mul, kernel, watson]

end Dyson.Cubic
