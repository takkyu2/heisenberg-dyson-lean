module
public import Dyson.Core.MeasureSpin.Basis

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}

def base (L : ℕ) [NeZero L] (s z : ℝ) := Dilute.total (heat L s) z

def density (a : Bool) (s z : ℝ) (σ : Spin (Site L)) :=
  (∑ π, priorPerm L s π * intensity a π z σ) / base L s z

theorem prior_pos (hs : 0 ≤ s) (π : Equiv.Perm (Site L)) :
    0 ≤ priorPerm L s π := (valid_clock Prod.fst tip hs).nonneg _ _

theorem base_pos (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 < base L s z := by
  rw [base,heat_total]
  exact lt_of_lt_of_le (b := ∑ π, priorPerm L s π)
    (by rw [priorPerm,(valid_clock _ _ hs).total]; norm_num) (soft_total (prior_pos hs) hz _)

theorem expand (a : Bool) (s z : ℝ) (g : Spin (Site L) → ℝ) :
    (∑ σ, density a s z σ * g σ) =
    (∑ π, priorPerm L s π * ∑ σ, intensity a π z σ * g σ) / base L s z := by
  simp only [density,div_mul_eq_mul_div,← Finset.sum_div,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

theorem distribution (a : Bool) (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Laplace.Weights (density (L := L) a s z) := by
  refine ⟨fun σ => div_nonneg (sum_nonneg fun π _ => mul_nonneg (prior_pos hs π)
    (intensity_pos a π hz σ)) (base_pos _ hs hz).le,?_⟩
  simp only [density,← sum_div]
  apply (div_eq_one_iff_eq (base_pos L hs hz).ne').mpr
  rw [sum_comm,base,heat_total,softTotal,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,measure_total,softWeight,empty_union]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def insertOp (a : Bool) (u : ℂ) := if a then xField u else singleField u

theorem insert_trace (a : Bool) (π : Equiv.Perm α) (f : α → ℝ) (u : ℂ) (z : ℝ) :
    trace (tensor (fun i => insertOp a (u*f i)) * W π z) =
      ∑ σ, Complex.exp (u*Df f σ) * intensity a π z σ := by
  cases a
  · simp only [insertOp,Bool.false_eq_true,↓reduceIte,diag_field,measure_z]
  · refine measure_x π z _ ?_
    simp only [turn_tensor,insertOp,↓reduceIte,turn_x,diag_field]

theorem response (a : Bool) (s z q : ℝ) (f : Site L → ℝ) (u : ℂ) :
    Laplace.sumE (density a s z) (fun σ => q*Df f σ) 0 u =
    Disk.functional (priorPerm L s) (tensor (fun i => insertOp a (u*q*f i)*tilt z)) /
      (base L s z:ℂ) := by
  rw [← tensor_mul]
  simp only [Laplace.sumE,pow_zero,mul_one,density,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_mul,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [sum_comm]
  change _ = (∑ π, (priorPerm L s π:ℂ) * trace _) / _
  congr 1
  refine sum_congr rfl fun π _ => ?_
  rw [mul_assoc,show tensor (fun _ : Site L => tilt z) * transport 0 (plain π) =
    W π z from rfl,insert_trace,Finset.mul_sum]
  exact sum_congr rfl fun σ _ => by rw [mul_assoc u (q:ℂ)]; ring

end Dyson.Core.MeasureSpin
