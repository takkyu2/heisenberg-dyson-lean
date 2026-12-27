module
public import Dyson.Core.PinGate

/-! The two-port resolvent formula, including the positive mass
of the conditioning event. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

def unpinned (a : Layer D) (z : ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) :=
  pinCircle a (1-z) ⟨sub_nonneg.mpr hz.2.le,sub_le_self _ hz.1⟩

theorem unpinned_kernel (a : Layer D) (z : ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (unpinned a z hz).kernel =
      fromBlocks (z • a.kernel) ((1-z) • (1 : M D))
        ((1-z) • a.kernel) (z • (1 : M D)) := by
  rw [unpinned, pinCircle_kernel, sub_sub_cancel]

theorem unpinned_success (a : Layer D) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    0 < success (unpinned a z hz) := by
  refine lt_of_le_of_ne (success_nonneg _) (Ne.symm ?_)
  rw [success_det, unpinned_kernel]
  exact isUnit_iff_ne_zero.mp (a.submarkov.det (by rw [abs_of_nonneg hz.1]; exact hz.2))

theorem pin_resolvent (a : Layer D) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) (i j : D) :
    conditioned (unpinned a z hz) (fun X => first X i j) =
      z * (1 : M D) i j + (1-z)^2 * (a.kernel * (1-z • a.kernel)⁻¹) i j := by
  rw [conditioned_first _ (unpinned_success a hz), unpinned_kernel]
  change (z • (1 : M D) + ((1-z) • a.kernel) * (1-z • a.kernel)⁻¹ *
    ((1-z) • (1 : M D))) i j = _
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, Matrix.add_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Two-port first-arrival resolvent identity. For distinct ports a first
arrival implies activity at both ends; the diagonal also counts inactive,
self-returning ports. -/
theorem pin_pair (a : Layer D) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) (hp : 0 < z)
    {i j : D} (hij : i ≠ j) :
    conditioned (unpinned a z hz) (fun X => first X i j) =
      ((1-z)^2 / z) * (1-z • a.kernel)⁻¹ i j := by
  have he := Matrix.mul_nonsing_inv _ (a.submarkov.det (z := z)
    (by rw [abs_of_nonneg hz.1]; exact hz.2))
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at he
  have hf := congrArg (fun M : M D => M i j) he
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
    sub_eq_zero] at hf
  rw [pin_resolvent _ hz, Matrix.one_apply_ne hij, mul_zero, zero_add, hf]
  field_simp

end Dyson.Core.Network
