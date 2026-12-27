module
public import Dyson.Core.FreeEnergy.Trial

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}

open scoped Kronecker Matrix.Norms.Operator

def left (ι : Type) [Fintype ι] [DecidableEq ι] : Mat α →ₐ[ℂ] Mat (α × ι) where
  toFun A := A ⊗ₖ (1 : Mat ι)
  map_add' A B := by ext; simp [add_mul]
  map_mul' A B := by rw [← mul_kronecker_mul,mul_one]
  map_one' := one_kronecker_one
  map_zero' := by ext; simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← one_kronecker_one (m := α) (n := ι)]
    ext; simp only [kroneckerMap_apply, Matrix.smul_apply,smul_eq_mul,mul_assoc]

def right (α : Type) [Fintype α] [DecidableEq α] : Mat ι →ₐ[ℂ] Mat (α × ι) where
  toFun B := (1 : Mat α) ⊗ₖ B
  map_add' A B := by ext; simp [mul_add]
  map_mul' A B := by rw [← mul_kronecker_mul,mul_one]
  map_one' := one_kronecker_one
  map_zero' := by ext; simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← one_kronecker_one (m := α) (n := ι)]
    ext; simp only [kroneckerMap_apply, Matrix.smul_apply,smul_eq_mul,mul_left_comm]

theorem left_apply (A : Mat α) (x y : α × ι) :
    left ι A x y = A x.1 y.1 * (if x.2 = y.2 then 1 else 0) := rfl

theorem both (A : Mat α) (B : Mat ι) : left ι A * right α B = A ⊗ₖ B := by
  change (A ⊗ₖ (1 : Mat ι))*((1 : Mat α) ⊗ₖ B) = _
  rw [← mul_kronecker_mul,mul_one,one_mul]

theorem commute_lr (A : Mat α) (B : Mat ι) : Commute (left ι A) (right α B) := by
  change _ * _ = _ * _
  rw [both]
  change _ = ((1 : Mat α) ⊗ₖ B)*(A ⊗ₖ (1 : Mat ι))
  rw [← mul_kronecker_mul,mul_one,one_mul]

theorem exp_map (f : Mat α →ₐ[ℂ] Mat ι) (A : Mat α) :
    exp (f A) = f (exp A) :=
  (NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional A).symm

theorem left_h (ι : Type) [Fintype ι] [DecidableEq ι] (ha : A.IsHermitian) :
    (left ι A).IsHermitian := by
  show (left ι A)ᴴ = _
  ext x y
  by_cases h : x.2 = y.2 <;> simp [left_apply,h,Ne.symm,ha.apply,eq_comm]

theorem right_h (α : Type) [Fintype α] [DecidableEq α] {B : Mat ι} (hb : B.IsHermitian) :
    (right α B).IsHermitian := by
  show (right α B)ᴴ = _
  ext x y
  by_cases h : x.1 = y.1 <;> simp [right,Matrix.one_apply,h,hb.apply,eq_comm]

theorem separated (A : Mat α) (B : Mat ι) :
    exp (left ι A + right α B) = exp A ⊗ₖ exp B := by
  rw [Matrix.exp_add_of_commute _ _ (commute_lr _ _),exp_map,exp_map,both]

theorem separated_log {B : Mat ι} [Nonempty α] [Nonempty ι] (ha : A.IsHermitian)
    (hb : B.IsHermitian) : logZ (left ι A + right α B) = logZ A + logZ B := by
  rw [logZ,trExp,separated,trace_kronecker,← trExp_trace ha,← trExp_trace hb,
    ← Complex.ofReal_mul,Complex.ofReal_re,Real.log_mul (trExp_pos ha).ne' (trExp_pos hb).ne']
  rfl

theorem reindex_h (e : α ≃ ι) (ha : A.IsHermitian) :
    (reindexAlgEquiv ℂ ℂ e A).IsHermitian := by
  ext i j; simp [coe_reindexAlgEquiv,ha.apply]

end Dyson.Core.FreeEnergy
