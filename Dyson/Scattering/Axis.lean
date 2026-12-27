module
public import Dyson.Scattering.Green
public import Dyson.Scattering.Interval

/-! Resolve the anisotropy using only the free Green function at and next
to the origin. This avoids any inverse at the isolated zero mode. -/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
namespace Dyson.Cubic

def pair (p : Site) := (green (p+e₁) + green (p-e₁))/2
def source (p : Site) := delta (p+e₁) + delta (p-e₁)
def potential (p : Site) := (pair p - x*green p)/(2*(1-x))

theorem kernel_rot (k : Wave) : kernel (rot k) = kernel k := by simp [kernel, D]

theorem pair_fourier (p : Site) :
    pair p = mean (fun k => mode p k * X k * kernel k) := by
  unfold pair green fourier
  rw [← mean_plus (mode_int _ kernel_int) (mode_int _ kernel_int), div_eq_iff (by norm_num),
    mul_comm _ (2:ℝ), ← mean_scale]
  apply congrArg mean; funext k
  rw [← add_mul, mode_pair₁]
  ring

theorem green_axis₂ : green e₂ = green e₁ := by
  simpa only [green, fourier, mode_e₁, mode_e₂, kernel_rot, X_rot] using
    mean_rot (fun k => X k * kernel k)

theorem green_axis₃ : green e₃ = green e₁ := by
  rw [← green_axis₂]
  simpa only [green, fourier, mode_e₂, mode_e₃, kernel_rot, Y_rot] using
    mean_rot (fun k => Y k * kernel k)

theorem green_axis₁ : green e₁ = watson - 1/3 := by
  have h := green_free 0
  simp only [free, six, zero_add, zero_sub, green_neg, green_zero,
    green_axis₂, green_axis₃, delta, ↓reduceIte] at h
  linarith only [h]

theorem pair_axis₃ : pair e₃ = pair e₂ := by
  simp only [pair_fourier, mode_e₃, mode_e₂]
  have h := mean_rot (fun k => Z k * X k * kernel k)
  simp only [Z_rot, X_rot, kernel_rot] at h
  rw [← h]
  apply congrArg mean; funext k; ring

theorem axis_difference : pair e₁ - pair e₂ = x := by
  simp only [pair_fourier, mode_e₁, mode_e₂]
  have hi (p q : Site) : Integrable (fun k => mode p k * mode q k * kernel k) cube := by
    simp_rw [mul_assoc]
    exact mode_int p (mode_int q kernel_int)
  have ha := hi e₁ e₁
  have hb := hi e₂ e₂
  have hc := hi e₂ e₁
  simp only [mode_e₁, mode_e₂] at ha hb hc
  have h := mean_rot (fun k => X k * X k * kernel k)
  simp only [X_rot, kernel_rot] at h
  have he : x = (1/2:ℝ)*(mean (fun k => X k * X k * kernel k) +
      mean (fun k => Y k * Y k * kernel k)) - mean (fun k => Y k * X k * kernel k) := by
    rw [← mean_plus ha hb, ← mean_scale,
      ← mean_minus (by exact (ha.add hb).const_mul (1/2:ℝ)) hc]
    unfold x
    apply congrArg mean; funext k; unfold kernel quadrupole; ring
  linarith only [h,he]

@[simp] theorem pair_zero : pair 0 = green e₁ := by
  simp only [pair, zero_add, zero_sub, green_neg]; ring

@[simp] theorem pair_neg (p : Site) : pair (-p) = pair p := by
  unfold pair
  rw [show -p+e₁ = -(p-e₁) by abel, show -p-e₁ = -(p+e₁) by abel, green_neg, green_neg]
  ring

theorem pair_free (p : Site) : free pair p = 2*source p := by
  have h := green_free (p+e₁)
  have k := green_free (p-e₁)
  unfold free six at h k
  unfold free six pair source
  have h1 (v w : Site) : p + v + w = p + w + v := by abel
  have h2 (v w : Site) : p + v - w = p - w + v := by abel
  have h3 (v w : Site) : p - v + w = p + w - v := by abel
  have h4 (v w : Site) : p - v - w = p - w - v := by abel
  rw [h1 e₁ e₂, h1 e₁ e₃, h2 e₁ e₁, h2 e₁ e₂, h2 e₁ e₃] at h
  rw [h3 e₁ e₁, h3 e₁ e₂, h3 e₁ e₃, h4 e₁ e₂, h4 e₁ e₃] at k
  linear_combination h/2 + k/2

theorem pair_axis₁ : pair e₁ = green e₁ + 2*x/3 := by
  have h := pair_free 0
  simp only [free, six, zero_add, zero_sub, pair_neg, pair_zero, pair_axis₃] at h
  rw [show source 0 = 0 by norm_num [source, delta, e₁, Prod.ext_iff]] at h
  linarith only [h, axis_difference]

theorem pair_axis₂ : pair e₂ = green e₁ - x/3 := by
  linarith only [pair_axis₁, axis_difference]

theorem potential_free (p : Site) : (1-x)*free potential p = source p - 2*x*delta p := by
  have h := pair_free p
  have k := green_free p
  have hx : 1 - x ≠ 0 := sub_ne_zero.mpr x_unit.2.ne'
  unfold free six at h k
  unfold free six potential
  field_simp
  linear_combination h - x*k

@[simp] theorem potential_neg (p : Site) : potential (-p) = potential p := by
  simp only [potential, pair_neg, green_neg]

theorem potential_decay : Tendsto potential cofinite (𝓝 0) := by
  have h := ((green_decay.comp (shift_add e₁)).add
    (green_decay.comp (shift_sub e₁))).div_const 2
  unfold potential pair
  simpa [Function.comp_def] using
    (h.sub (green_decay.const_mul x)).div_const (2*(1-x))

theorem potential_axis₁ : potential e₁ = I/6 + x/(3*(1-x)) := by
  unfold potential I
  rw [pair_axis₁, green_axis₁]
  have hx : 1-x ≠ 0 := sub_ne_zero.mpr x_unit.2.ne'
  field_simp; ring

theorem axis_gap₁ : 2*(1-x)*(potential e₁ - potential 0) = x := by
  unfold potential
  rw [pair_zero, pair_axis₁, green_zero, green_axis₁]
  have hx : 1-x ≠ 0 := sub_ne_zero.mpr x_unit.2.ne'
  field_simp; ring

theorem axis_gap₂ : potential e₂ = potential 0 := by
  unfold potential
  rw [green_axis₂, pair_axis₂, pair_zero, green_zero, green_axis₁]
  ring

theorem axis_gap₃ : potential e₃ = potential 0 := by
  rw [← axis_gap₂]
  unfold potential
  rw [green_axis₂, green_axis₃, pair_axis₃]

end Dyson.Cubic
