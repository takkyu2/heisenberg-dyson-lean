module
public import Dyson.Scattering.Angles

/-! Integrate the derivative of sin(k₁) S(k)ⁿ, with an optional factor
independent of k₁. No input about lattice walks is required. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology

namespace Dyson.Cubic

private theorem angle_parts (n : ℕ) (a b : ℝ) :
    (∫ t, (cos t * (cos t + a + b) ^ n -
        n * ((1 - cos t ^ 2) * (cos t + a + b) ^ (n-1))) ∂arc) = 0 := by
  unfold arc
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  have h : ∀ t ∈ uIcc (0:ℝ) π,
      HasDerivAt (fun y => sin y * (cos y + a + b)^n)
        (cos t * (cos t + a + b) ^ n -
          n * ((1 - cos t ^ 2) * (cos t + a + b) ^ (n-1))) t := by
    intro t _
    convert (Real.hasDerivAt_sin t).mul
        ((((Real.hasDerivAt_cos t).add_const a).add_const b).pow n) using 1
    simp only [Pi.pow_apply]
    rw [show 1 - cos t ^ 2 = sin t ^ 2 by linarith [sin_sq_add_cos_sq t]]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · simp
  · apply Continuous.intervalIntegrable; fun_prop

theorem parts (n : ℕ) (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    mean (fun k => X k * g k.2 * S k ^ n) =
      n * mean (fun k => (g k.2 - X k ^ 2 * g k.2) * S k ^ (n-1)) := by
  rw [← mean_scale, ← sub_eq_zero, ← mean_sub (by fun_prop) (by fun_prop)]
  let f : Wave → ℝ := fun k => g k.2 * (X k * S k ^ n -
    n * ((1 - X k ^ 2) * S k ^ (n-1)))
  have hc : Continuous f := by unfold f; fun_prop
  have he : mean f = 0 := by
    unfold mean cube
    rw [integral_prod_symm _ (intCube hc)]
    have h : ∀ y : ℝ × ℝ, (∫ t, f (t,y) ∂arc) = 0 := by
      intro y
      unfold f X S Y Z
      simp only [X, integral_const_mul, angle_parts, mul_zero]
    simp_rw [h]; simp
  rw [← he]
  apply congrArg mean
  funext k
  unfold f
  ring

def A (n : ℕ) := mean fun k => S k ^ n
def B (n : ℕ) := mean fun k => X k * S k ^ n
def C (n : ℕ) := mean fun k => X k * Y k * S k ^ n
def T (n : ℕ) := mean fun k => X k * (Y k * Z k) * S k ^ n

theorem A_zero : A 0 = 1 := by simp [A, mean_const]
theorem B_zero : B 0 = 0 := by
  simpa [B] using parts 0 (fun _ => 1) continuous_const
theorem C_zero : C 0 = 0 := by
  simpa [C, Y] using parts 0 (fun y => cos y.1) (by fun_prop)
theorem T_zero : T 0 = 0 := by
  simpa [T, Y, Z] using parts 0 (fun y => cos y.1 * cos y.2) (by fun_prop)

@[simp] theorem S_rot (k : Wave) : S (rot k) = S k := by
  change Y k + Z k + X k = X k + Y k + Z k
  ring
@[simp] theorem S_flip (k : Wave) : S (flip k) = S k := by
  change X k + Z k + Y k = X k + Y k + Z k
  ring
@[simp] theorem X_rot (k : Wave) : X (rot k) = Y k := rfl
@[simp] theorem Y_rot (k : Wave) : Y (rot k) = Z k := rfl
@[simp] theorem Z_rot (k : Wave) : Z (rot k) = X k := rfl
@[simp] theorem X_flip (k : Wave) : X (flip k) = X k := rfl
@[simp] theorem Y_flip (k : Wave) : Y (flip k) = Z k := rfl
@[simp] theorem Z_flip (k : Wave) : Z (flip k) = Y k := rfl

theorem mean_Y (n : ℕ) : mean (fun k => Y k * S k^n) = B n := by
  simpa [B] using mean_rot (fun k => X k * S k^n)

theorem mean_YZ (n : ℕ) : mean (fun k => Y k * Z k * S k^n) = C n := by
  simpa [C] using mean_rot (fun k => X k * Y k * S k^n)

theorem A_succ (n : ℕ) : A (n+1) = 3 * B n := by
  have hz : mean (fun k => Z k * S k^n) = B n := by
    simpa [mean_Y] using mean_rot (fun k => Y k * S k^n)
  conv_rhs => rw [show (3:ℝ) * B n = B n + B n + B n by ring]
  nth_rw 3 [← hz]
  nth_rw 2 [← mean_Y]
  unfold A B
  rw [← mean_add (by fun_prop) (by fun_prop), ← mean_add (by fun_prop) (by fun_prop)]
  apply congrArg mean; funext k; unfold S; ring

theorem split_B (n : ℕ) :
    B (n+1) = mean (fun k => X k ^ 2 * S k^n) + 2 * C n := by
  have hz : mean (fun k => X k * Z k * S k^n) = C n := by
    simpa [C] using mean_flip (fun k => X k * Y k * S k^n) (by fun_prop)
  rw [two_mul, ← hz]
  nth_rw 1 [hz]
  unfold B C
  rw [← mean_add (by fun_prop) (by fun_prop), ← mean_add (by fun_prop) (by fun_prop)]
  apply congrArg mean; funext k; unfold S; ring

theorem split_C (n : ℕ) :
    C (n+1) = 2 * mean (fun k => X k ^ 2 * Y k * S k^n) + T n := by
  have hf := mean_flip (fun k => X k ^ 2 * Y k * S k^n) (by fun_prop)
  have hr := mean_rot (fun k => (X (flip k))^2 * Y (flip k) * S (flip k)^n)
  have h := hr.trans hf
  simp only [X_flip, Y_flip, S_flip, X_rot, Z_rot, S_rot] at h
  rw [two_mul]
  nth_rw 2 [← h]
  unfold C T
  rw [← mean_add (by fun_prop) (by fun_prop), ← mean_add (by fun_prop) (by fun_prop)]
  apply congrArg mean; funext k; unfold S; ring

theorem split_T (n : ℕ) :
    T (n+1) = 3 * mean (fun k => X k ^ 2 * (Y k * Z k) * S k^n) := by
  let f : Wave → ℝ := fun k => X k ^ 2 * (Y k * Z k) * S k^n
  have h : 3 * mean f =
      mean (fun k => f k + f (rot k) + f (rot (rot k))) := by
    have cr : Continuous rot := by unfold rot; fun_prop
    have cf : Continuous f := by unfold f; fun_prop
    rw [mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
      mean_rot f, mean_rot (fun k => f (rot k)), mean_rot f]; ring
  rw [h]
  unfold T
  apply congrArg mean; funext k
  simp only [f, X_rot, Y_rot, Z_rot, S_rot]
  unfold S; ring

end Dyson.Cubic
