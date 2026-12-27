module
public import Dyson.Core.Bounds

/-! Spectral projections including all multiplicities. A matrix
commuting with the Hermitian observable preserves each projection. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Quantum
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def values (d : ι → ℝ) : Finset ℝ := Finset.univ.image d

omit [DecidableEq ι] in
theorem mem_values (d : ι → ℝ) (i : ι) : d i ∈ values d :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

def cut (d : ι → ℝ) (t : ℝ) : Mat ι :=
  diagonal (fun i => if d i = t then 1 else 0)

omit [Fintype ι] in
@[simp] theorem cut_star (d : ι → ℝ) (t : ℝ) : star (cut d t) = cut d t := by
  ext i j
  by_cases he : i = j <;> simp [cut, Matrix.star_apply, he, Ne.symm]

theorem cut_idem (d : ι → ℝ) (t : ℝ) : cut d t * cut d t = cut d t := by
  rw [cut, diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem cut_sum (d : ι → ℝ) : ∑ t ∈ values d, cut d t = 1 := by
  ext i j
  by_cases he : i = j
  · subst j; simp [Matrix.sum_apply, cut, mem_values]
  · simp [Matrix.sum_apply, cut, he]

theorem cut_eigen (d : ι → ℝ) (t : ℝ) : cut d t * rd d = (t:ℂ) • cut d t := by
  rw [cut, rd, diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext i
  by_cases he : d i = t <;> simp [he]

theorem cut_off (d : ι → ℝ) {t : ℝ} (ht : t ∉ values d) : cut d t = 0 := by
  have he : ∀ i, d i ≠ t := fun i h => ht (h ▸ mem_values d i)
  simp [cut, he]

theorem cut_commute {A : Mat ι} {d : ι → ℝ} (hc : Commute A (rd d)) (t : ℝ) :
    Commute A (cut d t) := by
  change _ * _ = _ * _
  ext i j
  have he := congrArg (fun B : Mat ι => B i j) hc.eq
  simp only [rd, mul_diagonal, diagonal_mul] at he
  rw [cut, mul_diagonal, diagonal_mul]
  by_cases hA : A i j = 0
  · simp [hA]
  have heq : d j = d i := Complex.ofReal_injective
    (mul_left_cancel₀ hA (he.trans (mul_comm _ _)))
  rw [heq, mul_comm]

theorem change_product (U : BasisChange ι) (A B : Mat ι) :
    change U (A*B) = change U A * change U B := by
  unfold change
  rw [mul_assoc (U.val * A) (star U.val), ← mul_assoc (star U.val),
    ← mul_assoc (star U.val), UnitaryGroup.star_mul_self, one_mul]
  simp only [mul_assoc]

theorem change_scalar (U : BasisChange ι) (c : ℂ) (A : Mat ι) :
    change U (c • A) = c • change U A := by
  simp [change]

theorem change_star (U : BasisChange ι) (A : Mat ι) :
    star (change U A) = change U (star A) := by
  simp [change, star_mul, mul_assoc]

theorem commute_change (U : BasisChange ι) {A B : Mat ι} (h : Commute A B) :
    Commute (change U A) (change U B) := by
  change _ * _ = _ * _
  rw [← change_product, ← change_product, h.eq]

variable {A : Mat ι} (h : A.IsHermitian)

def proj (t : ℝ) : Mat ι := change h.eigenvectorUnitary (cut h.eigenvalues t)

@[simp] theorem proj_star (t : ℝ) : star (proj h t) = proj h t := by
  rw [proj, change_star, cut_star]

theorem proj_idem (t : ℝ) : proj h t * proj h t = proj h t := by
  rw [proj, ← change_product, cut_idem]

theorem proj_sum : ∑ t ∈ values h.eigenvalues, proj h t = 1 := by
  unfold proj change
  rw [← Finset.sum_mul, ← Finset.mul_sum, cut_sum, mul_one, mem_unitaryGroup_iff.mp
    h.eigenvectorUnitary.property]

theorem proj_eigen (t : ℝ) : proj h t * A = (t:ℂ) • proj h t := by
  calc
    _ = proj h t * change h.eigenvectorUnitary (rd h.eigenvalues) :=
      congrArg (fun B => proj h t * B) (spectral h)
    _ = _ := by rw [proj, ← change_product, cut_eigen, change_scalar]

theorem proj_commute {B : Mat ι} (hc : Commute B A) (t : ℝ) : Commute B (proj h t) := by
  have he := commute_change h.eigenvectorUnitary⁻¹ hc
  rw [spectral_inverse h] at he
  have hh := commute_change h.eigenvectorUnitary (cut_commute he t)
  rw [change_mul, mul_inv_cancel, change_one] at hh
  exact hh

theorem proj_off {t : ℝ} (ht : t ∉ values h.eigenvalues) : proj h t = 0 := by
  rw [proj, cut_off _ ht]
  simp [change]

end Dyson.Core.Quantum
