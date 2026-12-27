module
public import Dyson.Collision.Euler

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

theorem spectral_mono (h : t ≤ v) (k : Wave) : spectral v k ≤ spectral t k :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (den_nn k))

theorem smoothing (hT : 0 < T) (ht : t ≤ T/2) (k : Wave) :
    D k * spectral (T-t) k ≤ 4/T*spectral (T/4) k ∧
    (D k)^2 * spectral (T-t) k ≤ 16/T^2*spectral (T/4) k := by
  have hd := den_nn k
  have he : D k * spectral (T/8) k ≤ 4/T := by
    rw [spectral,show -2*(T/8)*D k = -(T*D k/4) by ring,Real.exp_neg,
      ← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hT]
    linarith only [Real.add_one_le_exp (T*D k/4)]
  have hu : D k^2*spectral (T/4) k ≤ 16/T^2 := by
    have hb := pow_le_pow_left₀ (mul_nonneg hd (spec_nn (T/8) k)) he 2
    rw [mul_pow,div_pow,sq (spectral (T/8) k),← spec_add,
      show T/8+T/8 = T/4 by ring,show (4:ℝ)^2=16 by norm_num] at hb
    exact hb
  constructor
  · have hh := mul_le_mul_of_nonneg_right he (spec_nn (T/4) k)
    rw [mul_assoc,← spec_add] at hh
    exact (mul_le_mul_of_nonneg_left (spectral_mono (by linarith) k) hd).trans hh
  have hh := mul_le_mul_of_nonneg_right hu (spec_nn (T/4) k)
  rw [mul_assoc,← spec_add] at hh
  exact (mul_le_mul_of_nonneg_left (spectral_mono (by linarith) k) (sq_nonneg _)).trans hh

variable {b₀ : ℝ}

theorem action_bound (h : 1 ≤ b₀) (h₁ : b₀^2 ≤ u₀) (h₂ : u₀ ≤ 2*b₀^2) (k : Wave) :
    8*axialCost k*(b₀^8/2*budget u₀ k+u₀) ≤
      112*b₀^12*D k^2 + 24016*b₀^7*D k := by
  have hp : 0 < b₀ := by linarith
  have hu : 0 ≤ u₀ := by linarith [sq_nonneg b₀]
  have hz := den_nn k
  have hb := (cost k).1
  have hh : 2+6*u₀ ≤ 14*b₀^2 := by nlinarith
  have hs : b₀ ≤ √u₀ := by rw [Real.le_sqrt hp.le hu];exact h₁
  have he : u₀ ≤ 2*b₀^7 :=
    h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide)) (by norm_num))
  unfold budget
  calc
    _ ≤ 8*D k*(b₀^8/2*(2*b₀^2*((14*b₀^2)*D k)+6000/b₀) + 2*b₀^7) := by
      gcongr
      exact (cost k).2
    _ = _ := by field_simp;ring

theorem absorb (h : 1 ≤ b₀) (hr : 1 ≤ r) (k : Wave) :
    spectral (r*b₀^8-b₀^8/2) k * (112*b₀^12*D k^2 + 24016*b₀^7*D k) ≤
      100000/(r*b₀)*spectral (r*b₀^8/4) k := by
  have hp : 0 < b₀ := by linarith
  have hr' : 0 < r := by linarith
  have ht := smoothing (show 0 < r*b₀^8 by positivity)
    (by nlinarith [le_mul_of_one_le_left (show 0 ≤ b₀^8 by positivity) hr] : b₀^8/2 ≤ _) k
  have hu : 112*b₀^12*(16/(r*b₀^8)^2) + 24016*b₀^7*(4/(r*b₀^8)) ≤ 100000/(r*b₀) := by
    field_simp
    nlinarith [one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (n:=3) h)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (spec_nn _ _))
  linarith only [mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ b₀^12 by positivity),
    mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ b₀^7 by positivity)]

end Dyson.Collision
