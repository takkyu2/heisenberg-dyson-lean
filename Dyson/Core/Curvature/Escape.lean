module
public import Dyson.Core.Curvature.Scale

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


theorem through (ha : A.IsHermitian) (hh : H.IsHermitian)
    (hp : Orth P) (hq : Orth Q) (hc : Commute Q A) :
    0 ≤ size (P*H*Q*exp A*H) := by
  let X := exp ((1/2:ℂ) • A)
  have hx : star X = X := (ha.smul (k := (1/2:ℂ)) (by simp [IsSelfAdjoint])).exp.isSelfAdjoint
  have he : X*X = exp A := by
    unfold X
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  have ht := size_sq (P*H*Q*X)
  rw [star_mul,star_mul,star_mul,hx,hq.symm,hp.symm,hh.isSelfAdjoint.star_eq,
    ← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc _ X X,he,
    mul_assoc (P*H*Q) (exp A),← hc.exp_right.eq,← mul_assoc,
    mul_assoc (P*H) Q,hq.idem,size,trace_mul_cycle,← mul_assoc,← mul_assoc,← mul_assoc,hp.idem] at ht
  exact ht

theorem bridge_fee (ha : A.IsHermitian) (hh : H.IsHermitian)
    (hp : Orth P) (hq : Orth Q) (hc : Commute Q A) (he : P*H*Q = P*H) :
    size (P*H*exp A*H) ≤ size (Q*exp A*(H*H)) := by
  have ht := through ha hh hp.compl hq hc
  rw [sub_mul,one_mul,sub_mul,sub_mul,sub_mul,he,size,trace_sub,Complex.sub_re,sub_nonneg,
    mul_assoc H Q,mul_assoc H,trace_mul_comm H,mul_assoc] at ht
  simpa only [size,mul_assoc] using ht

theorem loss (hs : 0 ≤ s) {P Q : Op (Site L)} (hp : Orth P) (hq : Orth Q)
    (hc : Commute P (torusOp L s 0)) (hd : Commute Q (torusOp L s 0))
    (he : P*K L s 1 0*Q = P*K L s 1 0) :
    -stress s P ≤ 12*s*p s P + 72*s^2*(L:ℝ)^3*(p s P + p s Q) := by
  let X := K L s 1 0
  have ha := torusOp_hermitian L s 0
  have ht := trExp_pos ha
  have hn := den_pos L s
  have h₀ := (abs_le.mp ((bound_K₂ L hs).estimate ha hp hc)).2
  have hx := (bound_K₁ L hs).mul (bound_K₁ L hs)
  have h₁ := (abs_le.mp (hx.estimate ha hp hc)).2
  have h₂ := (abs_le.mp (hx.estimate ha hq hd)).2
  have h₃ := bridge_fee ha (K_herm L s 1 0) hp hq hd he
  have h₄ := (projected hs hp hc).2
  rw [bill,show ∀ a b : Op (Site L), size (a+b) = size a + size b by
    intros; simp only [size,trace_add,Complex.add_re],mul_assoc (P*exp _) _ _] at h₄
  rw [← mul_le_mul_iff_left₀ hn]
  have he' : (12*s*p s P + 72*s^2*(L:ℝ)^3*(p s P + p s Q)) * den L s =
      12*s*(L:ℝ)^3 * size (P*exp (torusOp L s 0)) +
      2 * ((6*s*(L:ℝ)^3)*(6*s*(L:ℝ)^3)) *
        (size (P*exp (torusOp L s 0)) + size (Q*exp (torusOp L s 0))) := by
    unfold den p base
    field_simp
    ring
  rw [he']
  unfold base at h₄
  linarith

end Dyson.Core.Curvature
