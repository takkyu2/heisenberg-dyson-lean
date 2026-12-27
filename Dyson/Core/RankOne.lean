module
public import Mathlib

/-! Singular as well as nonsingular bases are allowed. Border the
matrix by one row and column, and use row-linearity of the larger
determinant. This also works for tilted exchanges. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix

variable {ι α β R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

def border (A : Matrix ι ι R) (u v : ι → R) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
  fromBlocks A (replicateCol Unit (-u)) (replicateRow Unit v) 1

theorem border_det (A : Matrix ι ι R) (u v : ι → R) :
    (border A u v).det = (A + vecMulVec u v).det := by
  rw [border, det_fromBlocks_one₂₂]
  congr 1
  ext i j
  simp [Matrix.mul_apply, sub_eq_add_neg, vecMulVec_apply]

def lastRow (v : ι → R) : ι ⊕ Unit → R := Sum.elim v (fun _ => 1)

omit [Fintype ι] in
theorem border_update (A : Matrix ι ι R) (u v : ι → R) :
    (border A u 0).updateRow (Sum.inr ()) (lastRow v) = border A u v := by
  ext i j
  cases i with
  | inl i => cases j <;> simp [Matrix.updateRow_apply, border]
  | inr i => cases i; cases j <;> simp [Matrix.updateRow_apply, border, lastRow]

omit [Fintype ι] [DecidableEq ι] in
theorem lastRow_blend (v : ι → R) (p : R) :
    lastRow (p • v) = (1-p) • lastRow (0 : ι → R) + p • lastRow v := by
  funext i
  cases i <;> simp [lastRow]

theorem det_affine (A : Matrix ι ι R) (u v : ι → R) (p : R) :
    (A + p • vecMulVec u v).det = (1-p) * A.det + p * (A + vecMulVec u v).det := by
  rw [← vecMulVec_smul, ← border_det, ← border_update, lastRow_blend, det_updateRow_add,
    det_updateRow_smul, det_updateRow_smul, border_update, border_update, border_det, border_det]
  simp

def Linked (A B : Matrix α β R) : Prop :=
  ∃ u v, B = A + vecMulVec u v

def blend (p : R) (A B : Matrix α β R) := (1-p) • A + p • B

omit [Fintype ι] [DecidableEq ι] in
theorem Linked.left [Fintype α] {A B : Matrix α β R} (h : Linked A B)
    (P : Matrix ι α R) : Linked (P*A) (P*B) := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨P.mulVec u,v,by rw [Matrix.mul_add, mul_vecMulVec]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Linked.right [Fintype β] {A B : Matrix α β R} (h : Linked A B)
    (Q : Matrix β ι R) : Linked (A*Q) (B*Q) := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨u,vecMul v Q,by rw [Matrix.add_mul, vecMulVec_mul]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Linked.translate {A B : Matrix ι ι R} (h : Linked A B) (M : Matrix ι ι R) :
    Linked (M+A) (M+B) := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨u,v,(add_assoc _ _ _).symm⟩

theorem Linked.det {A B : Matrix ι ι R} (h : Linked A B) (p : R) :
    (blend p A B).det = (1-p)*A.det + p*B.det := by
  obtain ⟨u,v,rfl⟩ := h
  rw [blend, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, det_affine]

theorem det_gate [Fintype α] [Fintype β] {A B : Matrix α β R} (h : Linked A B) (p : R)
    (M : Matrix ι ι R) (P : Matrix ι α R) (Q : Matrix β ι R) :
    (M + P * blend p A B * Q).det =
      (1-p)*(M+P*A*Q).det + p*(M+P*B*Q).det := by
  rw [← (((h.left P).right Q).translate M).det]
  congr 1
  unfold blend
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  rw [add_add_add_comm ((1-p) • M) _ (p • M), ← add_smul, sub_add_cancel, one_smul]

end Dyson.Core.Network
