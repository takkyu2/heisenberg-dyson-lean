module
public import Dyson.Core.Curvature.Escape
public import Dyson.Core.Windows.Axis

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


theorem glob_scale (α : Type) [Fintype α] (u : ℂ) (A : Two) :
    global α (u • A) = u^(Fintype.card α) • global α A := by
  ext σ τ
  simp [global,tensor,prod_mul_distrib]

theorem rev_star (A : Op α) : star (rev A) = rev (star A) := by
  have hu : star basis = (2:ℂ) • dualBasis := by
    ext i j; cases i <;> cases j <;>
      norm_num [Matrix.star_apply,basis,dualBasis] <;> ring
  have hv : star dualBasis = (1/2:ℂ) • basis := by
    ext i j; cases i <;> cases j <;>
      norm_num [Matrix.star_apply,basis,dualBasis] <;> ring
  rw [rev,star_mul,star_mul,Windows.global_star,Windows.global_star,hu,hv,glob_scale,glob_scale,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,← mul_pow,show (2:ℂ)*(1/2)=1 by norm_num,
    one_pow,one_smul,← mul_assoc]
  rfl

theorem Orth.rev' {A : Op α} (h : Orth A) : Orth (rev A) :=
  ⟨by rw [rev_star,h.symm], by rw [← rev_mul,h.idem]⟩

theorem inv_global (α : Type) [Fintype α] [DecidableEq α] (A B : Two)
    (h : basis * A = B * basis) : global α basis * copies α A = copies α B * global α basis := by
  rw [copies,copies,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change global α basis * tensor (fun j => if j=i then A else 1) =
    tensor (fun j => if j=i then B else 1) * global α basis
  rw [global,tensor_mul,tensor_mul]
  congr 1; funext j; split <;> simp [h]

theorem glob_C : Commute (global α basis) (C α) := by
  have h₁ := inv_global α sx sz (by
    ext i j; cases i <;> cases j <;>
      norm_num [basis,sx,sz,pauliX,Matrix.mul_apply,charge] <;> ring)
  have h₂ := inv_global α sy sx (by
    ext i j; cases i <;> cases j <;>
      norm_num [basis,sx,sy,pauliX,pauliY,Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring)
  have h₃ := inv_global α sz sy (by
    ext i j; cases i <;> cases j <;>
      norm_num [basis,sy,sz,pauliY,Matrix.mul_apply,charge] <;> ring_nf <;> simp [Complex.I_sq] <;> ring)
  change _ * _ = _ * _
  rw [C_eq,X,Y,← copies_sz]
  simp only [sq,mul_add,add_mul,← mul_assoc,h₁,h₂,h₃]
  rw [mul_assoc _ (global α basis),h₁,mul_assoc _ (global α basis),h₂,
    mul_assoc _ (global α basis),h₃]
  simp only [mul_assoc]; abel

theorem rev_sphere (α : Type) [Fintype α] [DecidableEq α] (r : ℝ) :
    rev (sphere α r) = sphere α r := by
  have hc : Commute (global α basis) (sphere α r) := proj_commute C_hermitian glob_C _
  rw [rev,mul_assoc,← hc.eq,← mul_assoc,global_mul,basis_left,global_one,one_mul]

theorem sat_inv (L : ℕ) [NeZero L] (s : ℝ) : invariant (torusOp L s 0) := by
  intro T
  rw [← K_zero,K]
  refine (Commute.sum_left _ _ _ fun e _ => ?_).smul_left _
  rw [jet_zero,Complex.ofReal_zero,mul_zero]
  exact (copies_transport _ _).symm

theorem glob_sat (L : ℕ) [NeZero L] (s : ℝ) (T : Two) :
    Commute (global (Site L) T) (torusOp L s 0) := by
  rw [← K_zero,K]
  refine (Commute.sum_right _ _ _ fun e _ => ?_).smul_right _
  rw [jet_zero,Complex.ofReal_zero,mul_zero]
  exact global_commute _ _

theorem sector_sat (L : ℕ) [NeZero L] (s r q : ℝ) :
    Commute (sector (Site L) r q) (torusOp L s 0) :=
  (((sat_inv L s).sphere r).mul_right ((sat_inv L s).level q)).symm

end Dyson.Core.Curvature
