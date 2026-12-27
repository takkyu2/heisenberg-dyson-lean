module
public import Dyson.Core.FreeEnergy.Trial
public import Dyson.Core.Radius

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}

open Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem proj_exp {A : Mat ι} (ha : A.IsHermitian) (t r : ℝ) :
    proj ha r * exp ((t:ℂ) • A) = (Real.exp (t*r):ℂ) • proj ha r := by
  have hh := spectral ha
  conv_lhs => arg 2; arg 1; arg 2; rw [hh]
  rw [proj,← change_scalar,exp_change,← change_product,← change_scalar]
  congr 1
  have hd : (t:ℂ) • rd ha.eigenvalues = rd (fun i => t*ha.eigenvalues i) := by
    ext i j; simp [rd,diagonal_apply,mul_ite]
  rw [hd,exp_rd]
  ext i j
  rw [cut,rd,Matrix.diagonal_mul]
  by_cases hi : ha.eigenvalues i = r
  · simp [diagonal_apply,hi]
  · simp [diagonal_apply,hi]

def penalty (B : ℕ) [NeZero B] (a : ℝ) : Op (Site B) :=
  ((a / (B:ℝ)^3 : ℝ):ℂ) • C (Site B)

theorem penalty_h (B : ℕ) [NeZero B] (a : ℝ) : (penalty B a).IsHermitian :=
  C_hermitian.smul (adjoint_real _)

def cost (B : ℕ) [NeZero B] (s a : ℝ) :=
  ∑ r ∈ radiiSq (Site B), Real.exp (a/(B:ℝ)^3*r) * spinSquaredLaw B s r

theorem cost_eq (B : ℕ) [NeZero B] (s a : ℝ) :
    cost B s a = avg (exp (torusOp B s 0)) (exp (penalty B a)) := by
  rw [avg_apply,trace_mul_comm,← one_mul (exp (penalty B a)),← sphere_sum,
    Finset.sum_mul,Finset.sum_mul,trace_sum,Complex.re_sum,sum_div]
  refine sum_congr rfl fun r _ => ?_
  simp only [penalty,sphere,proj_exp,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_div_assoc]
  rfl

theorem penalty_le (B : ℕ) [NeZero B] (s a : ℝ) :
    logZ (torusOp B s 0 + penalty B a) - logZ (torusOp B s 0) ≤ Real.log (cost B s a) := by
  have ha := torusOp_hermitian B s 0
  have h := tangent_gt (ha.add (penalty_h B a)) ha (penalty_h B a)
  rw [add_assoc,← map_add,sub_add_eq_add_sub,sub_self,map_zero,add_zero] at h
  rw [cost_eq]
  linarith

theorem support {r : ℝ} (h : spinSquaredLaw B s r ≠ 0) :
    0 ≤ radius r ∧ radius r ≤ (B:ℝ)^3 / 2 ∧ r = radius r * (radius r+1) := by
  rw [sphere_top] at h
  obtain ⟨h₁,h₂,h₃,_⟩ := joint_support B s r (radius r) (right_ne_zero_of_mul h)
  exact ⟨(abs_nonneg _).trans h₁,h₂,h₃⟩

end Dyson.Core.Packing
