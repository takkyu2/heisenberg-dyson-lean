module
public import Dyson.Core.MeasureSpin.Translation
public import Dyson.Core.MeasureSpin.Moment

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}
open Exposure Bridge
variable {R m : ℕ} {b : ℝ} {U : Finset (Finset (Site L))}

theorem base_le (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    base L s z ≤ fieldZ L s 0 := by
  rw [base,heat_total,soft_spin,fieldZ_spin hs]
  refine sum_le_sum fun σ _ => ?_
  simp only [priorPerm_spin hs,disjoint_empty_left,↓reduceIte,zero_mul,Real.exp_zero,mul_one]
  exact mul_le_of_le_one_right (spinMass_pos hs _).le (pow_le_one₀ hz.1 hz.2)

theorem compare_site (hz : z ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ Real.exp (1-z) * ((1+z)/2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1-z))
    (by linarith [hz.1] : 0 ≤ (1+z)/2))
  nlinarith [hz.1,hz.2]

theorem compare_intensity (π : Equiv.Perm (Site L)) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (σ : Spin (Site L)) (he : paint (plain π) σ = σ) :
    1 ≤ Real.exp ((1-z)*(L:ℝ)^3) * intensity true π z σ := by
  have h := one_le_pow₀ (compare_site hz) (n := L^3)
  rw [mul_pow,← Real.exp_nat_mul] at h
  simpa [intensity,he,matchWeight,volume,mul_comm,div_pow] using h

theorem dominate (hs : 0 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) (σ : Spin (Site L)) :
    spinLaw s 0 σ ≤ Real.exp ((1-z)*(L:ℝ)^3) * density true s z σ := by
  rw [spinLaw,zero_mul,Real.exp_zero,mul_one,density,← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (spinMass_pos hs _).le (base_pos L hs hz)
    (base_le L hs hz)).trans (div_le_div_of_nonneg_right ?_ (base_pos L hs hz).le)
  rw [← priorPerm_spin hs,Finset.mul_sum]
  refine sum_le_sum fun π _ => ?_
  rw [mul_left_comm]
  split
  next he => exact le_mul_of_one_le_right (prior_pos hs _) (compare_intensity π hz σ he)
  exact mul_nonneg (prior_pos hs _) (mul_nonneg (Real.exp_pos _).le (intensity_pos _ _ hz _))

theorem dominate_mgf (hs : 0 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (t : Spin (Site L) → ℝ) (x : ℝ) :
    Laplace.realE (spinLaw s 0) t 0 x ≤
      Real.exp ((1-z)*(L:ℝ)^3) * Laplace.realE (density true s z) t 0 x := by
  simp only [Laplace.realE,pow_zero,mul_one,Finset.mul_sum,← mul_assoc]
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (dominate hs hz σ) (Real.exp_pos _).le

end Dyson.Core.MeasureSpin
