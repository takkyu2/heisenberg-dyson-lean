module
public import Dyson.Core.Arch.Rare

@[expose] public section
noncomputable section
namespace Dyson.Core.Arch
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L : ℕ} [NeZero L] {d n m j k N : ℕ}
variable {B : Finset (Site L)} {x y : Site L} {p b s z ρ δ : ℝ} {l u : Strip L}
variable {F G H : Ticket L} {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω}
variable {t w : Ω → Strip L} {A : Finset (Site L) → Prop}
attribute [local irreducible] book choices
set_option exponentiation.threshold 600


variable {i : Ω}

def allMiss (p : ℝ) (d N : ℕ) (l u : Strip L) (B : Finset (Site L)) :=
  (range (N+1)).biUnion fun j => misses p d j l u B

theorem shares (n : ℕ) :
    ∑ j ∈ range n, 2*share j = 1/2 - 1/(2*(2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,share,pow_succ]; field_simp;ring

theorem allMiss_bound (ha : A B) (hf : ¬fail A t w p d N i B) :
    ((allMiss p d N (t i) (w i) B).card:ℝ) ≤ Fintype.card (Site L)/2 := by
  have hh (j) (hj : j ∈ range (N+1)) :
      ((misses p d j (t i) (w i) B).card:ℝ) ≤ 2*share j*Fintype.card (Site L) :=
    (lt_of_not_ge (fun ht => hf ⟨ha,j,Nat.le_of_lt_succ (mem_range.mp hj),ht⟩)).le
  unfold allMiss
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  apply (sum_le_sum hh).trans
  rw [← sum_mul,shares]
  linarith [mul_nonneg (show (0:ℝ) ≤ 1/(2*(2:ℝ)^(N+1)) by positivity)
    (Nat.cast_nonneg (Fintype.card (Site L)))]

theorem every (ha : A B) (hf : ¬crack A t w p d N i B)
    (hd : 100 ≤ d) (hl : 3*rangeAt d N < L) (x : Site L) :
    Tower (Safe B p d (t i) (w i)) x (rangeAt d N) (rangeAt d N) := by
  intro n h₁ h₂
  obtain rfl := h₁.antisymm h₂
  by_contra he
  obtain ⟨y,_,hy⟩ := Fails.signed he hd hl le_rfl
  exact hf ⟨ha,y,hy⟩

theorem allMiss_tower (hd : 100 ≤ d) (hl : 3*rangeAt d N < L)
    (h : x ∉ allMiss p d N l u B) :
    Tower (Safe B p d l u) x (20*d) (rangeAt d N) := by
  intro r hr hm
  by_contra he
  obtain ⟨j,hj,hj'⟩ := range_choice (by omega : 0 < d) hr
  have ht : j ≤ N := by
    by_contra! hn
    have hy := range_mono d (show N+1 ≤ j from hn)
    have hh := range_jump d N
    omega
  exact h (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
    mem_filter.mpr ⟨mem_univ _,caseAt he hd (by omega) hj hj'⟩⟩)

def spread (d : ℕ) := 2*vol (4*(20*d))

theorem broad (h : Scene B (t i) (w i) d k n s b p z)
    (ha : A B) (hf : ¬fail A t w p d N i B) (hl : 3*rangeAt d N < L) :
    (L:ℝ)^3 ≤ spread d * ((Relax.area B p d (t i) (w i) (rangeAt d N)).card:ℝ) := by
  let D := Relax.area B p d (t i) (w i) (rangeAt d N)
  let J := allMiss p d N (t i) (w i) B
  have ht : (univ:Finset (Site L)) ⊆ J ∪ D.biUnion (fun y => ball y (4*(20*d))) := by
    intro x _
    by_cases he : x ∈ J
    · exact mem_union_left _ he
    have hr : 20*d ≤ rangeAt d N := Nat.mul_le_mul_left _ (unit_size d N)
    have hx := Relax.pi_near h (by omega : d ≤ 20*d) hr (allMiss_tower h.wide hl he)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ x),hx.1.symm⟩)
  have hc := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le) _)))
  rw [card_univ,Nat.cast_add,Nat.cast_sum] at hc
  have hm := sum_le_card_nsmul D _ _ (fun y _ => card_ball y (4*(20*d)))
  rw [nsmul_eq_mul] at hm
  have hy := allMiss_bound ha hf
  change (J.card:ℝ) ≤ _ at hy
  change (L:ℝ)^3 ≤ 2*vol (4*(20*d))*D.card
  rw [volume,Nat.cast_pow] at hy hc
  linarith

end Dyson.Core.Arch
