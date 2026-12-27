module
public import Dyson.Core.Squares.Steps

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]

theorem exchange_variance (A : ι → Mat α) (hw : (Fintype.card ι:ℝ) = a) (ha : 0 < a) :
    (1/(2*a^2)) • (∑ i, ∑ j, (A i-A j)^2) =
      (1/a) • (∑ i, A i^2) - ((1/a) • ∑ i, A i)^2 := by
  simp only [sq,sub_mul,mul_sub,sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    hw,← Finset.smul_sum,← Finset.mul_sum,← Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul]
  conv_rhs => lhs; rw [show 1/a = a * a⁻¹ ^ 2 by field_simp]
  module

theorem pauli_sq {T : Two} (ht : Axis T) : T^2=(1/4:ℝ) • (1:Two) := by
  obtain ⟨U,rfl⟩ := ht
  have he : sz*sz = (1/4:ℂ) • (1:Two) := by
    ext i j; cases i <;> cases j <;> norm_num [sz,charge,Matrix.mul_apply,Matrix.one_apply]
  rw [sq,← change_product,he,change_scalar,change_identity]
  ext; simp [Complex.real_smul]

theorem place_sq (i : α) {T : Two} (ht : Axis T) :
    (place i T)^2=(1/4:ℝ) • (1:Op α) := by
  rw [← map_pow,pauli_sq ht]
  have he : (1/4:ℝ) • (1:Two) = (1/4:ℂ) • (1:Two) := by ext; simp [Complex.real_smul]
  rw [he,map_smul,map_one]; ext; simp [Complex.real_smul]

theorem point_proj (L : ℕ) (i : Site B) : Geometry.proj L (Geometry.point i) = liftPoint L i := by
  funext i; simp [Geometry.proj,Geometry.point,liftPoint]

omit [DecidableEq α] in
theorem interchange {M : Type} [AddCommMonoid M] (f : ι → ι → α → M) :
    (∑ i, ∑ j, ∑ x, f i j x) = ∑ x, ∑ i, ∑ j, f i j x := by
  simp_rw [show ∀ i, (∑ j, ∑ x, f i j x) = ∑ x, ∑ j, f i j x from fun i => sum_comm]
  rw [sum_comm]

end Dyson.Core.Squares
