module
public import Dyson.Core.Trace

/-! Local spin operators in the product basis, including the unnormalized
change of basis with columns the two eigenvectors of the Pauli Y matrix. -/

@[expose] public section
noncomputable section
open Matrix
namespace Dyson.Core

abbrev Two := Matrix Bool Bool ℂ

def pauliZ : Two := diagonal (fun i => (charge i : ℂ))
def pauliY : Two := of fun i j => if i = j then 0 else if i then -Complex.I else Complex.I
def pauliX : Two := of fun i j => if i = j then 0 else 1

def basis : Two := of fun i j => if i then 1 else if j then Complex.I else -Complex.I
def dualBasis : Two := of fun i j => if j then 1/2 else if i then -Complex.I/2 else Complex.I/2

@[simp] theorem basis_right : basis * dualBasis = 1 := by
  ext i j
  cases i <;> cases j <;> simp [basis, dualBasis, Matrix.mul_apply] <;>
    ring_nf
  simp [Complex.I_sq]

@[simp] theorem basis_left : dualBasis * basis = 1 := by
  ext i j
  cases i <;> cases j <;> simp [basis, dualBasis, Matrix.mul_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

theorem y_basis : pauliY * basis = basis * pauliZ := by
  ext i j
  cases i <;> cases j <;> simp [pauliY, basis, pauliZ, charge, Matrix.mul_apply,
    diagonal_apply, Complex.I_mul_I]

theorem x_basis : pauliZ * basis = basis * pauliX := by
  ext i j
  cases i <;> cases j <;> simp [pauliX, basis, pauliZ, charge, Matrix.mul_apply, diagonal_apply]

def singleField (h : ℂ) : Two := diagonal (fun i => Complex.exp (h * (charge i : ℂ)/2))
def xField (h : ℂ) : Two :=
  of fun i j => (Complex.exp (h/2) + (if i = j then 1 else -1) * Complex.exp (-(h/2))) / 2

theorem xField_basis (h : ℂ) : dualBasis * singleField h * basis = xField h := by
  ext i j
  cases i <;> cases j <;>
    simp [xField, Matrix.mul_apply, dualBasis, singleField, basis, charge, diagonal_apply, ← neg_div] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

variable {α : Type} [Fintype α] [DecidableEq α]

def tensor (M : α → Two) : Op α := of fun σ τ => ∏ i, M i (σ i) (τ i)
def global (α : Type) [Fintype α] (M : Two) := tensor (fun _ : α => M)

theorem tensor_mul (M N : α → Two) :
    tensor M * tensor N = tensor (fun i => M i * N i) := by
  ext σ τ
  simp only [Matrix.mul_apply, tensor, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => M i (σ i) j * N i j (τ i))).symm

omit [DecidableEq α] in
theorem tensor_diagonal (d : α → Bool → ℂ) :
    tensor (fun i => diagonal (d i)) = diagonal (fun σ => ∏ i, d i (σ i)) := by
  classical
  ext σ τ
  simp only [tensor, of_apply, diagonal_apply, Fintype.prod_ite_zero, funext_iff]

omit [DecidableEq α] in
@[simp] theorem tensor_one : tensor (fun _ : α => 1) = 1 := by
  ext σ τ
  simp only [tensor, of_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

theorem global_mul (M N : Two) : global α M * global α N = global α (M*N) :=
  tensor_mul _ _

omit [DecidableEq α] in
@[simp] theorem global_one : global α 1 = 1 := tensor_one

omit [DecidableEq α] in
theorem global_field (h : ℂ) : global α (singleField h) = field α h := by
  unfold global singleField field
  rw [tensor_diagonal]
  congr 1
  funext σ
  rw [← Complex.exp_sum, mag]
  push_cast
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring_nf

def paintEquiv (a : Lift α) : Equiv.Perm (Spin α) where
  toFun := paint a
  invFun σ i := σ (a.perm i)
  left_inv σ := funext (paint_perm a σ)
  right_inv σ := by funext i; simp [paint]

theorem transport_mul_zero (a : Lift α) (B : Op α) (σ τ : Spin α) :
    (transport 0 a * B) (paint a σ) τ = B σ τ := by
  rw [Matrix.mul_apply]
  simp [Function.Injective.eq_iff (paint_injective a)]

theorem global_commute (a : Lift α) (M : Two) :
    Commute (global α M) (transport 0 a) := by
  change _ * _ = _ * _
  ext σ τ
  obtain ⟨ρ,rfl⟩ := (paintEquiv a).surjective σ
  change (global α M * transport 0 a) (paint a ρ) τ = (transport 0 a * global α M) (paint a ρ) τ
  rw [mul_transport, transport_mul_zero, zero_mul, Complex.exp_zero, mul_one]
  exact Equiv.prod_comp a.perm.symm (fun i => M (ρ i) (τ i))

end Dyson.Core
