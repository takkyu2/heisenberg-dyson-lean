module
public import Dyson.Core.MeasureSpin.Law

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}

theorem square_x (π : Equiv.Perm α) (z : ℝ) (f : α → ℝ) :
    ∑ σ, intensity true π z σ * (Df f σ)^2 = X2 π z f := by
  have he : turn ((weightedSpin f sx)^2) = diagonal fun σ => (Df f σ:ℂ)^2 := by
    rw [sq,turn_mul,turn_spin,diagonal_mul_diagonal]
    simp [sq]
  rw [X2,measure_x π z _ he,Complex.re_sum]
  exact sum_congr rfl fun σ _ => by rw [← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.ofReal_re,mul_comm]

theorem Xmean_eq (L : ℕ) [NeZero L] (s z : ℝ) (f : Site L → ℝ) :
    ∑ σ, density true s z σ * (Df f σ)^2 = Bridge.Xmean (heat L s) z f := by
  rw [expand true s z (fun σ => (Df f σ)^2)]
  simp only [square_x]; rfl

omit [DecidableEq α] in
theorem Df_reverse (f : α → ℝ) (σ : Spin α) :
    Df f (reverseSpin α σ) = -Df f σ := by simp [Df,reverseSpin,neg_div]

omit [DecidableEq α] in
theorem intensity_reverse (π : Equiv.Perm α) (z : ℝ) (σ : Spin α) :
    intensity true π z (reverseSpin α σ) = intensity true π z σ := by
  simp only [intensity,↓reduceIte,reverse_paint]
  refine prod_congr rfl fun i _ => ?_
  change matchWeight z (!(σ i)) (!(paint (plain π) σ i)) = _
  cases σ i <;> cases paint (plain π) σ i <;> rfl

theorem density_reverse (s z : ℝ) (σ : Spin (Site L)) :
    density true s z (reverseSpin _ σ) = density true s z σ := by simp [density,intensity_reverse]

theorem Xcenter (s z q : ℝ) (f : Site L → ℝ) :
    ∑ σ, density true s z σ * (q*Df f σ) = 0 := by
  have he := Equiv.sum_comp (reverseSpin (Site L))
    (fun σ => density true s z σ * (q*Df f σ))
  simp only [density_reverse,Df_reverse,mul_neg,sum_neg_distrib] at he
  linarith

theorem disk_z (hs : 0 ≤ s) (hz : z ∈ Set.Ico (0:ℝ) 1) (hf : ∀ i, |f i| ≤ 1)
    (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) 1) :
    Laplace.sumE (density false s z) (fun σ => (1-z)*Df f σ) 0 u ≠ 0 := by
  rw [response]
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (base_pos L hs (Set.Ico_subset_Icc_self hz)).ne')
  refine Disk.spin_nonzero hs fun i => Disk.axial hz ?_
  rw [Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_im,mul_zero,mul_zero,sub_zero,sub_zero]
  have hp := sub_pos.mpr hz.2
  have hb : |u.re*(1-z)*f i| < 1-z := by
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_right (by positivity) (hf i)).trans_lt
      (mul_lt_of_lt_one_left hp ((Complex.abs_re_le_norm u).trans_lt (mem_ball_zero_iff.mp hu)))
  exact (abs_lt.mp hb).1

theorem band_x (hs : 0 ≤ s) (hz : z ∈ Set.Ico (0:ℝ) 1) (hf : ∀ i, |f i| ≤ 1) :
    Laplace.Band (density true s z) (fun σ => (1-z)/64 * Df f σ) := by
  intro u hu
  rw [response]
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (base_pos L hs (Set.Ico_subset_Icc_self hz)).ne')
  refine Disk.spin_nonzero hs fun i => Disk.transverse hz ?_
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  have hp := sub_pos.mpr hz.2
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (1-z)/64)]
  apply (mul_le_of_le_one_right (by positivity) (hf i)).trans_lt
  nlinarith

end Dyson.Core.MeasureSpin
