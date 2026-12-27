module
public import Dyson.Core.Vector.Algebra

@[expose] public section
noncomputable section
namespace Dyson.Core.Vector
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Pin
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P A B H F : Op α} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J : ℝ}


def rev (A : Op α) := global α dualBasis * A * global α basis

theorem rev_mul : rev (A*B) = rev A * rev B := by
  rw [rev,rev,rev,← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc _ (global α basis) (global α dualBasis),
    global_mul,basis_right,global_one,mul_one]

theorem rev_trace (A B : Op α) : trace (rev A * B) = trace (A * rotateOp B) := by
  rw [rev,rotateOp,mul_assoc (global α dualBasis),mul_assoc (global α dualBasis),
    trace_mul_comm (global α dualBasis)]
  simp only [mul_assoc]

theorem rot_mul : rotateOp (A*B) = rotateOp A * rotateOp B := by
  rw [rotateOp,rotateOp,rotateOp,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_assoc _ (global α dualBasis) (global α basis),global_mul,basis_left,global_one,mul_one]

theorem rot_transport (a : Lift α) : rotateOp (transport 0 a) = transport 0 a := by
  rw [rotateOp,(global_commute _ _).eq,mul_assoc,global_mul,basis_right,global_one,mul_one]

theorem rot_place (i : α) : rotateOp (place i pauliZ) = place i pauliY := by
  change rotateOp (tensor (fun j => if j=i then pauliZ else 1)) =
    tensor (fun j => if j=i then pauliY else 1)
  rw [rotateOp,global,global,tensor_mul,tensor_mul]
  congr 1; funext j; split <;> simp [← y_basis,mul_assoc]

theorem rot_Z : rotateOp (Z f) = Wt f := by
  rw [rotateOp,Z,Wt,weightedSpin,weightedSpin,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,← rot_place]
  rfl

theorem current_Z (a : Lift α) :
    Z (fun i => (a.disp i:ℝ)) = diagonal fun σ => (current a σ:ℂ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp only [Z,weightedSpin,pauliZ,Matrix.sum_apply,Matrix.smul_apply,place_diag,
      diagonal_apply_eq,smul_eq_mul,current,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]
  simp [Z,weightedSpin,pauliZ,place_diag,Matrix.sum_apply,h]

theorem Wt_eq : Wt f = Complex.I • (N f - R f) := by
  rw [Wt,N,R,weightedSpin,weightedSpin,weightedSpin,← Finset.sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_sub,← map_sub,smul_comm,← map_smul (place i) Complex.I]
  congr 2
  ext i j
  cases i <;> cases j <;> simp [pauliY,Angular.lower,raise]

theorem trace_ad (hu : Commute B (Mz α)) (A : Op α) :
    trace (B * ad (Mz α) A) = 0 := by
  rw [ad,mul_sub,trace_sub,← mul_assoc,hu.eq,mul_assoc,trace_mul_comm (Mz α),
    mul_assoc,sub_self]

theorem trace_Wt (hu : Commute B (Mz α)) :
    trace (B * (Wt f * Wt f)) = trace (B * pairT f) := by
  have hr := trace_ad hu (R f * R f)
  have hn := trace_ad hu (N f * N f)
  rw [ad_prod,ad_zR,mul_add,trace_add] at hr
  rw [ad_prod,ad_zN,neg_mul,mul_neg,mul_add,trace_add,mul_neg,trace_neg,
    ← neg_add,neg_eq_zero] at hn
  rw [Wt_eq,Matrix.smul_mul,Matrix.mul_smul (N f-R f),smul_smul,Complex.I_mul_I,neg_one_smul,
    pairT,sub_mul,mul_sub,mul_sub]
  simp only [mul_add,mul_neg,mul_sub,trace_neg,trace_sub,trace_add,add_self_eq_zero.mp hn,
    add_self_eq_zero.mp hr]
  abel

theorem sector_comm_Z (r q : ℝ) : Commute (sector α r q) (Mz α) := by
  have he := congrArg star (sector_Z (α := α) r q)
  simp only [star_mul,sector_star,Z_star,star_smul,Complex.star_def,Complex.conj_ofReal] at he
  exact (sector_Z r q).trans he.symm

end Dyson.Core.Vector
