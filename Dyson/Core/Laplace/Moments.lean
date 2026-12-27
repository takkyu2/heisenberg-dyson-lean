module
public import Dyson.Core.Disk.Sector

@[expose] public section
noncomputable section
namespace Dyson.Core.Laplace
open Finset Matrix Complex Filter Topology Metric
open scoped Classical

variable {α : Type} [Fintype α] {p t : α → ℝ}
variable {z : ℂ} {x y M : ℝ}
open scoped ComplexConjugate

structure Weights (p : α → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def sumE (p t : α → ℝ) (k : ℕ) (z : ℂ) :=
  ∑ i, (p i:ℂ)*(t i:ℂ)^k * Complex.exp (z*t i)

def realE (p t : α → ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i, p i*t i^k * Real.exp (x*t i)

def ratio (p t : α → ℝ) (z : ℂ) := sumE p t 1 z / sumE p t 0 z

def Band (p t : α → ℝ) := ∀ z : ℂ, |z.im| < 8 → sumE p t 0 z ≠ 0

theorem real_eq (p t : α → ℝ) (k : ℕ) (x : ℝ) :
    sumE p t k (x:ℂ) = (realE p t k x:ℂ) := by simp [sumE,realE,Complex.ofReal_exp]

theorem reflect (p t : α → ℝ) (k : ℕ) (z : ℂ) :
    sumE p t k (conj z) = conj (sumE p t k z) := by
  simp [sumE,← Complex.exp_conj]

theorem Weights.positive (h : Weights p) (t : α → ℝ) (x : ℝ) : 0 < realE p t 0 x := by
  have ht : ∑ _i : α, (0:ℝ) < ∑ i, p i := by simp [h.total]
  obtain ⟨i,hi,hp⟩ := exists_lt_of_sum_lt ht
  simp only [realE,pow_zero,mul_one]
  exact sum_pos' (fun j _ => mul_nonneg (h.nonneg _) (Real.exp_pos _).le)
    ⟨i,hi,mul_pos hp (Real.exp_pos _)⟩

theorem Weights.center (h : Weights p) (t : α → ℝ) : sumE p t 0 0 = 1 := by
  simpa [sumE] using congrArg Complex.ofReal h.total

theorem Weights.triangle (h : Weights p) (t : α → ℝ) (z : ℂ) :
    ‖sumE p t 0 z‖ ≤ realE p t 0 z.re := by
  rw [sumE,realE]
  apply (norm_sum_le _ _).trans_eq
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.norm_exp,abs_of_nonneg (h.nonneg i)]

theorem Weights.grow (h : Weights p) (ht : ∀ i, |t i| ≤ M) (z : ℂ) :
    ‖sumE p t 0 z‖ ≤ Real.exp (‖z‖ * M) := by
  apply (h.triangle t z).trans
  rw [realE,← one_mul (Real.exp _),← h.total,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul (abs_re_le_norm _) (ht i) (abs_nonneg _) (norm_nonneg _))))
    (h.nonneg i)

theorem derivative (p t : α → ℝ) (k : ℕ) (z : ℂ) :
    HasDerivAt (sumE p t k) (sumE p t (k+1) z) z := by
  unfold sumE
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' z).mul_const (t i:ℂ)).cexp.const_mul
    ((p i:ℂ)*t i^k)) using 1
  rw [pow_succ]; ring

theorem entire (p t : α → ℝ) (k : ℕ) : Differentiable ℂ (sumE p t k) :=
  fun z => (derivative p t k z).differentiableAt

theorem ratio_deriv (hz : sumE p t 0 z ≠ 0) : HasDerivAt (ratio p t)
    (sumE p t 2 z / sumE p t 0 z - (ratio p t z)^2) z := by
  convert (derivative p t 1 z).div (derivative p t 0 z) hz using 1
  · rfl
  unfold ratio; field_simp

theorem analytic (hz : sumE p t 0 z ≠ 0) : AnalyticAt ℂ (ratio p t) z :=
  ((entire p t 1).analyticAt _).div ((entire p t 0).analyticAt _) hz

def tilt (p t : α → ℝ) (x : ℝ) (i : α) := p i * Real.exp (x*t i) / realE p t 0 x

theorem Weights.tilt (h : Weights p) (t : α → ℝ) (x : ℝ) :
    Weights (Laplace.tilt p t x) := by
  refine ⟨fun i => div_nonneg (mul_nonneg (h.nonneg i) (Real.exp_pos _).le)
    (h.positive _ _).le,?_⟩
  simpa only [Laplace.tilt,← sum_div,realE,pow_zero,mul_one] using
    div_self (h.positive t x).ne'

theorem tilt_eq (p t : α → ℝ) (x : ℝ) (z : ℂ) :
    sumE (tilt p t x) t 0 z = sumE p t 0 (x+z) / realE p t 0 x := by
  rw [sumE,sumE,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [tilt,ofReal_div,ofReal_mul,ofReal_exp,add_mul,Complex.exp_add]
  ring

end Dyson.Core.Laplace
