module
public import Dyson.Core.Shelter.Deposit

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

def unitPrice (s b : ℝ) (r : ℕ) := 3*timeRate s r + 3/b

def resource (s b : ℝ) (r : ℕ) (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ)
    (B : Finset (Site L)) (l : Strip L) (x : Site L) :=
  unitPrice s b r * deposit G t p F B l x

variable (h : Plan B l u d k n r s b p z t G)

namespace Plan
include h
theorem price : timeRate s r ≤ unitPrice s b r := by
  have := h.positive; have hb := h.scene.early.1
  unfold unitPrice timeRate
  linarith [show 0 ≤ 3/b by positivity, Nat.cast_nonneg (α:=ℝ) r]

theorem cost_pos (F : Site L → ℝ) (x : Site L) :
    0 ≤ resource s b r G t p F B (l++u) x := by
  have := h.positive
  exact mul_nonneg (le_trans (by unfold timeRate; positivity) h.price) (deposit_pos h.scene.rate.1)

theorem tracked (hx : still x l) (F : Site L → ℝ) :
    Tracked G t p (send G t p F (stopAt B l) u) B l x (F x)
      (timeRate s r*deposit G t p F B (l++u) x) := by
  rintro l' u' he
  have hl : still x l' := by
    rw [still,he,show noise x (l'++u') = noise x l' + noise x u' by simp [noise,sumBits]] at hx
    exact (le_add_of_nonneg_right (noise_nonneg _ _)).trans_lt hx
  have hh := h.cut (l':=l') (u':=u'++u) (by rw [he,List.append_assoc]) F x
  rw [(hl.straight B).1,send_join,show stopAt (stopAt B l') u'=stopAt B l by
    simp only [he,stopAt,List.foldl_append]] at hh
  exact hh

theorem pairwise (hx : e.1 ∉ B) (hy : tip e ∉ B) (hi : still e.1 l) (hj : still (tip e) l)
    (F : Site L → ℝ) :
    let E := resource s b r G t p F B (l++u)
    (F e.1-F (tip e))^2 ≤ E e.1+E (tip e) := by
  intro E
  have hp := h.scene.rate.1
  have ht := quiet_toll h.hL hp hx hy hi hj (h.tracked hi F) (h.tracked hj F)
  rw [h.scene.first,count_rounds] at ht
  let D := deposit G t p F B (l++u)
  have hs : ledger G t p (send G t p F (stopAt B l) u) B l e.1 ≤ D e.1 := by
    unfold D deposit
    rw [ledger_join]
    exact (le_add_of_nonneg_right (ledger_pos hp)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hz := h.scene.early.1
  have hh : p*k*(3/b) ≥ 3 := by
    have he := mul_le_mul_of_nonneg_right h.scene.low (show 0 ≤ 3/b by positivity)
    rwa [mul_div_cancel₀ _ hz.ne'] at he
  have ha := mul_le_mul_of_nonneg_right hh (show 0 ≤ D e.1 by exact deposit_pos hp)
  have hb := mul_le_mul_of_nonneg_right hh (show 0 ≤ D (tip e) by exact deposit_pos hp)
  apply le_of_mul_le_mul_left _ (hz.trans_le h.scene.low)
  change _ ≤ p*k*(unitPrice s b r*D e.1+unitPrice s b r*D (tip e))
  unfold unitPrice D at *
  linarith only [ht,ha,hb,hs,show 0 ≤ deposit G t p F B (l++u) (tip e) from deposit_pos hp]

theorem adjacent (he : Adj x y) (hx : x ∉ B) (hy : y ∉ B)
    (hi : still x l) (hj : still y l) (F : Site L → ℝ) :
    let E := resource s b r G t p F B (l++u)
    |F x-F y| ≤ √(E x) + √(E y) := by
  intro E
  have hb : (F x-F y)^2 ≤ E x+E y := by
    rcases he with rfl|⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rw [sub_self];simpa using add_nonneg (h.cost_pos F x) (h.cost_pos F x)
    · exact h.pairwise hx hy hi hj F
    rw [sub_sq_comm,add_comm];exact h.pairwise hy hx hj hi F
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,add_sq,Real.sq_sqrt (h.cost_pos _ _),Real.sq_sqrt (h.cost_pos _ _)]
  linarith [show 0 ≤ 2*√(E x)*√(E y) by positivity]

end Plan

end Dyson.Core.Shelter
