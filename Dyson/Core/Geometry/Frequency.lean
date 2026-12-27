module
public import Dyson.Core.Geometry.Rays
public import Dyson.Core.Exposure.Exceptions

/-! Frequency of sites failing to see a long hole path, and the
fraction of sites usable in the final average. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Exposure
open scoped Classical
attribute [local irreducible] ball

variable {L m n : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω} {z b : ℝ}

def stuck (x : Point) (d : ℕ) (B : Finset (Site L)) :=
  holes B x ∧ ¬reaches (holes B) d x

def nearBill (b : ℝ) := vol 41 ^ 6 * b^6

theorem SmallTests.near_stuck (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hl : 82 < L) (x : Point) :
    a.event z (fun B => stuck x 20 B ∧ B.card ≤ m) ≤ nearBill b := by
  let U := (ball (proj L x) 41).powersetCard 6
  have hs (B : Finset (Site L)) (hb : stuck x 20 B ∧ B.card ≤ m) :
      ∃ T ∈ U, T ⊆ B ∧ B.card ≤ m := by
    obtain ⟨T,ht,hb'⟩ := short_witness hl hb.1.1 hb.1.2
    exact ⟨T,ht,hb',hb.2⟩
  have he (T) (ht : T ∈ U) : a.event z (fun B => T ⊆ B ∧ B.card ≤ m) ≤ b^6 := by
    have hc := (mem_powersetCard.mp ht).2
    have hh := h T (card_pos.mp (by omega)) (sparse_six hc.le)
    rw [hc] at hh
    rw [a.event_small]; exact hh
  apply (a.event_union hz U (fun T B => T ⊆ B ∧ B.card ≤ m) hs).trans
  apply (sum_le_card_nsmul U _ _ he).trans
  rw [nsmul_eq_mul,nearBill]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : U.card ≤ ((2*41+1)^3)^6 := by
    unfold U; rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (ball_bound _ _) _)
  unfold vol; exact_mod_cast ht

theorem SmallTests.long_stuck (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ debit) (hl : 3*width n < L) (hl' : 82 < L) (x : Point) :
    a.event z (fun B => stuck x (width n) B ∧ B.card ≤ m) ≤ nearBill b + wallBill b 20 := by
  apply le_trans _ (add_le_add (h.near_stuck hz hl' x) (h.scales hz hb hl x 20))
  refine a.event_or hz ?_
  rintro B ⟨⟨ho,hn⟩,hm⟩
  by_cases hc : Clean (holes B) x 20 n
  · exact Or.inl ⟨⟨ho,fun he => hn (hc.grow le_rfl he)⟩,hm⟩
  · exact Or.inr ⟨hc,hm⟩

def liftAt (c : Point) (i : Site L) := c + point (i - proj L c)

theorem liftAt_near (c : Point) (i : Site L) : near c (liftAt c i) L := by
  simpa [liftAt] using (point_bound (i-proj L c)).shift c

@[simp] theorem liftAt_proj (c : Point) (i : Site L) : proj L (liftAt c i) = i := by
  rw [liftAt,map_add,proj_point]; abel

def usable (c : Point) (n : ℕ) (B : Finset (Site L)) :=
  univ.filter fun i : Site L => reaches (holes B) (width n) (liftAt c i)

def Plenty (c : Point) (n : ℕ) (B : Finset (Site L)) :=
  Fintype.card (Site L) ≤ 2 * (usable c n B).card

theorem few {B : Finset (Site L)} {c : Point} (hm : 4*m ≤ Fintype.card (Site L))
    (h : ¬Plenty c n B ∧ B.card ≤ m) :
    Fintype.card (Site L) ≤ 4*(univ.filter fun i : Site L =>
      stuck (liftAt c i) (width n) B ∧ B.card ≤ m).card := by
  let T := univ.filter fun i : Site L => stuck (liftAt c i) (width n) B ∧ B.card ≤ m
  have ht : univ ⊆ (B ∪ usable c n B) ∪ T := by
    intro i _
    by_cases he : i ∈ B
    · exact mem_union_left _ (mem_union_left _ he)
    by_cases hu : reaches (holes B) (width n) (liftAt c i)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hu⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨by simpa [holes] using he,hu⟩,h.2⟩)
  have hc := (card_le_card ht).trans (card_union_le _ _)
  rw [card_univ] at hc
  have hd := card_union_le B (usable c n B)
  unfold Plenty at h
  change _ ≤ 4*T.card
  omega

theorem SmallTests.plenty (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ debit) (hl : 3*width n < L) (hl' : 82 < L)
    (hm : 4*m ≤ Fintype.card (Site L)) (c : Point) :
    a.event z (fun B => ¬Plenty c n B ∧ B.card ≤ m) ≤ 4*(nearBill b + wallBill b 20) :=
  a.event_count_bound hz (fun i B => stuck (liftAt c i) (width n) B ∧ B.card ≤ m)
    (fun _ => h.long_stuck hz hb hl hl' _) (fun _ he => by convert few hm he using 1; congr 4)

end Dyson.Core.Geometry
