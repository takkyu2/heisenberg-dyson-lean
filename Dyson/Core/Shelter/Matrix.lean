module
public import Dyson.Core.Shelter.Replay

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

open Turns
variable {U : Flight.Curve (Site L)} {P : Aug (Site L)} {X : Site L → ZMod L}

theorem clip (F : Site L → ℝ) (B : Finset (Site L)) :
    norm2 (remove B F) ≤ norm2 F := by
  rw [norm2_eq,norm2_eq,l2_sq,l2_sq]
  apply sum_le_sum
  intro i _
  unfold remove;split <;> simp [sq_nonneg]

theorem clip_gate (F : Site L → ℝ) (B S : Finset (Site L)) :
    norm2 (gate S *ᵥ remove B F) ≤ norm2 (gate S *ᵥ F) := by
  rw [norm2_eq,norm2_eq,l2_sq,l2_sq]
  apply sum_le_sum
  intro i _
  rw [gate_mul,gate_mul]
  unfold remove;split_ifs <;> simp [sq_nonneg]

theorem clip_dot (F : Site L → ℝ) (S : Finset (Site L)) :
    F ⬝ᵥ (gate S *ᵥ F) = norm2 (gate S *ᵥ F) := by
  rw [norm2,dotProduct,dotProduct]
  apply sum_congr rfl
  intro i _
  rw [gate_mul];split <;> simp

theorem clear_change (h : Mix X B C U P) (G : Site L → ℝ) (t : ℝ) (hz : 0 ≤ z) :
    Turns.Clear (changeK B z G U t) := by
  intro i j
  simp only [changeK,alter,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,blind_left]
  apply mul_nonneg _ (exp_pos _).le
  apply mul_nonneg hz
  split
  · exact le_rfl
  exact (support h t).1 _ _

theorem Plan.control (h : Plan B l u d k n r s b p z t G)
    (hc : Calm (axisFlux B (l++u)) (Nat.log 2 L) r)
    (ht : qRate d r s b*(|t| * (9*r)) ≤ 1/256)
    (hm : Mix X B B U P)
    (he : ∀ F, send G t p F B (l++u) = alter G t (U t) *ᵥ F)
    (hl : lossPrice L d r s b |t| ≤ 1/4) :
    Control (Relax.area B p d l u r) (changeK B z G U t) (1-z)
      (lossPrice L d r s b |t|) := by
  let S := Relax.area B p d l u r
  have hz := h.scene.field
  have hn := loss_pos (L:=L) (d:=d) (r:=r) h.positive.le h.scene.early.1.le (abs_nonneg t)
  refine ⟨clear_change hm _ _ hz.1,sub_pos.mpr hz.2,hn,hl,?_⟩
  intro F _
  have hf : Vanish B (remove B F) := by intro i hi;simp [remove,hi]
  have hm₀ := (h.lower hc ht hf).trans (add_le_add (clip F B)
    (mul_le_mul_of_nonneg_left (clip_gate F B S) hn))
  have ha := (mul_le_mul_of_nonneg_left hm₀ hz.1).trans
    (show z*(norm2 F+lossPrice L d r s b |t| * norm2 (gate S *ᵥ F)) ≤
      z*norm2 F+lossPrice L d r s b |t| * norm2 (gate S *ᵥ F) by
      rw [mul_add]
      exact add_le_add_right (mul_le_of_le_one_left (mul_nonneg hn (norm2_pos _)) hz.2.le) _)
  rw [he,← removed hm] at ha
  rw [sub_mulVec,add_mulVec,one_mulVec,dotProduct_sub,dotProduct_add,clip_dot,
    show F ⬝ᵥ F = norm2 F from rfl]
  unfold S at *
  linarith only [ha]

end Dyson.Core.Shelter
