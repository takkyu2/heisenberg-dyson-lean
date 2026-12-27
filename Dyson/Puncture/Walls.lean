module
public import Dyson.Puncture.Price

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L m n r : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω} {z b : ℝ}
variable {D : Finset (Site L)}
attribute [local irreducible] Dyson.Core.Geometry.ball witnesses choices


def Checks (D : Finset (Site L)) (a : Trial (Site L) Ω) (z : ℝ) (m : ℕ) (b : ℝ) :=
  ∀ T, 6 ≤ T.card → Sparse T → a.event z (fun B => T ⊆ (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ b^T.card

theorem Checks.wall (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (hl : 3*spanAt n < L) (p : Point) :
    a.event z (fun B => wallAt p n (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ wallRate b ^ (2^n) := by
  let U := goodSets (proj L p) n
  have hu (B : Finset (Site L)) (hb : wallAt p n (B ∪ D) ∧ (B ∪ D).card ≤ m) :
      ∃ S ∈ U, S ⊆ (B ∪ D) ∧ (B ∪ D).card ≤ m := by
    obtain ⟨⟨q,hq,ht⟩,hs⟩ := hb
    obtain ⟨S,hs',hb,_,hc,hh⟩ := extract hq ht hl
    exact ⟨S,mem_filter.mpr ⟨hs',hc,hh⟩,hb,hs⟩
  apply (a.event_union hz U (fun S B => S ⊆ (B ∪ D) ∧ (B ∪ D).card ≤ m) hu).trans
  have he (S) (hs : S ∈ U) :
      a.event z (fun B => S ⊆ (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ (b^6)^(2^n) := by
    obtain ⟨hc,hp⟩ := (mem_filter.mp hs).2
    have ht := h S (by rw [hc]; exact Nat.le_mul_of_pos_right _ (by positivity)) hp
    rw [hc,pow_mul] at ht
    exact ht
  apply (sum_le_card_nsmul U _ _ he).trans
  rw [nsmul_eq_mul,wallRate,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : U.card ≤ (witnesses n (proj L p)).card := card_filter_le _ _
  exact_mod_cast ht.trans (witness_count _ _)

theorem Checks.fence (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {n r d : ℕ} (hl : 3*spanAt n < L) (hd : spanAt n ≤ d) (c : Point) :
    a.event z (fun B => ¬NoWall c r (holes (B ∪ D)) d ∧ (B ∪ D).card ≤ m) ≤
      vol r * wallRate b ^ (2^n) := by
  have hu (B : Finset (Site L)) (hb : ¬NoWall c r (holes (B ∪ D)) d ∧ (B ∪ D).card ≤ m) :
      ∃ p ∈ cube c r, wallAt p n (B ∪ D) ∧ (B ∪ D).card ≤ m := by
    obtain ⟨hw,hm⟩ := hb
    unfold NoWall at hw; push Not at hw
    obtain ⟨p,q,hpq,he⟩ := hw
    have hh : Wall (B ∪ D) p q := hpq.mono (fun i hi => not_not.mp hi.2)
    exact ⟨p,mem_cube.mpr hpq.first.1,⟨q,hh,fun h => he (h.mono hd)⟩,hm⟩
  apply (a.event_union hz (cube c r) (fun p B => wallAt p n (B ∪ D) ∧ (B ∪ D).card ≤ m) hu).trans
  exact (sum_le_card_nsmul _ _ _ (fun i _ => h.wall hz hl i)).trans_eq
    (by rw [nsmul_eq_mul,card_real])

theorem Checks.scales (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ Geometry.debit) (hl : 3*width n < L) (c : Point) (r : ℕ) :
    a.event z (fun B => ¬Clean (holes (B ∪ D)) c r n ∧ (B ∪ D).card ≤ m) ≤ wallBill b r := by
  let G := fun j (B : Finset (Site L)) =>
    ¬NoWall c (20*radius r j) (holes (B ∪ D)) (width j) ∧ (B ∪ D).card ≤ m
  apply le_trans _ (sum_scales hb r n)
  apply le_trans _ (sum_le_sum (f := fun j => a.event z (G j)) (fun j hj =>
    h.fence hz (lt_of_le_of_lt (Nat.mul_le_mul_left _ ((span_width j).trans
      (widths_mono (Nat.le_of_lt_succ (mem_range.mp hj))))) hl) (span_width j) c))
  refine a.event_union hz _ G ?_
  rintro B ⟨hf,hm⟩
  unfold Clean at hf; push Not at hf
  obtain ⟨j,hj,he⟩ := hf
  exact ⟨j,mem_range.mpr (by omega),he,hm⟩

theorem Checks.near_stuck (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hl : 82 < L) (x : Point) :
    a.event z (fun B => stuck x 20 (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ nearBill b := by
  let U := (ball (proj L x) 41).powersetCard 6
  have hs (B : Finset (Site L)) (hb : stuck x 20 (B ∪ D) ∧ (B ∪ D).card ≤ m) :
      ∃ T ∈ U, T ⊆ (B ∪ D) ∧ (B ∪ D).card ≤ m := by
    obtain ⟨T,ht,hb'⟩ := short_witness hl hb.1.1 hb.1.2
    exact ⟨T,ht,hb',hb.2⟩
  have he (T) (ht : T ∈ U) : a.event z (fun B => T ⊆ (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ b^6 := by
    have hc := (mem_powersetCard.mp ht).2
    have hh := h T hc.ge (sparse_six hc.le)
    rw [hc] at hh
    exact hh
  apply (a.event_union hz U (fun T B => T ⊆ (B ∪ D) ∧ (B ∪ D).card ≤ m) hs).trans
  apply (sum_le_card_nsmul U _ _ he).trans
  rw [nsmul_eq_mul,nearBill]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : U.card ≤ ((2*41+1)^3)^6 := by
    unfold U; rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (ball_bound _ _) _)
  unfold vol; exact_mod_cast ht

theorem Checks.long_stuck (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ Geometry.debit) (hl : 3*width n < L) (hl' : 82 < L) (x : Point) :
    a.event z (fun B => stuck x (width n) (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ nearBill b + wallBill b 20 := by
  apply le_trans _ (add_le_add (h.near_stuck hz hl' x) (h.scales hz hb hl x 20))
  refine a.event_or hz ?_
  rintro B ⟨⟨ho,hn⟩,hm⟩
  by_cases hc : Clean (holes (B ∪ D)) x 20 n
  · exact Or.inl ⟨⟨ho,fun he => hn (hc.grow le_rfl he)⟩,hm⟩
  · exact Or.inr ⟨hc,hm⟩

theorem Checks.plenty (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ Geometry.debit) (hl : 3*width n < L) (hl' : 82 < L)
    (hm : 4*m ≤ Fintype.card (Site L)) (c : Point) :
    a.event z (fun B => ¬Plenty c n (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ 4*(nearBill b + wallBill b 20) :=
  a.event_count_bound hz (fun i B => stuck (liftAt c i) (width n) (B ∪ D) ∧ (B ∪ D).card ≤ m)
    (fun _ => h.long_stuck hz hb hl hl' _) (fun _ he => by convert few hm he using 1; congr 4)

theorem Checks.mobile (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hl : 82 < L) (c : Point) (r : ℕ) :
    a.event z (fun B => ¬Mobile c r (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ vol r * nearBill b := by
  have he (B : Finset (Site L)) (hb : ¬Mobile c r (B ∪ D) ∧ (B ∪ D).card ≤ m) :
      ∃ i ∈ cube c r, stuck i 20 (B ∪ D) ∧ (B ∪ D).card ≤ m := by
    obtain ⟨hh,hm⟩ := hb
    unfold Mobile at hh; push Not at hh
    obtain ⟨i,hi,ho,he⟩ := hh
    exact ⟨i,hi,⟨ho,he⟩,hm⟩
  apply (a.event_union hz _ (fun i B => stuck i 20 (B ∪ D) ∧ (B ∪ D).card ≤ m) he).trans
  exact (sum_le_card_nsmul _ _ _ (fun i _ => h.near_stuck hz hl i)).trans_eq
    (by rw [nsmul_eq_mul,card_real])

theorem Checks.failure (h : Checks D a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ Geometry.debit) (hl : 3*width n < L) (hl' : 82 < L)
    (hm : 4*m ≤ Fintype.card (Site L)) (c : Point) (r : ℕ) :
    a.event z (fun B => ¬Good c r n (B ∪ D)) ≤ a.event z (fun B => m < (B ∪ D).card) + badBound b r := by
  have ht : a.event z (fun B => ¬(Mobile c r (B ∪ D) ∧ Clean (holes (B ∪ D)) c r n) ∧ (B ∪ D).card ≤ m) ≤
      vol r * nearBill b + wallBill b r := by
    refine le_trans ?_ (add_le_add (h.mobile hz hl' c r) (h.scales hz hb hl c r))
    exact a.event_or hz (fun B => by tauto)
  have hu : a.event z (fun B => ¬Good c r n (B ∪ D) ∧ (B ∪ D).card ≤ m) ≤ badBound b r := by
    refine le_trans ?_ (add_le_add ht (h.plenty hz hb hl hl' hm c))
    exact a.event_or hz (fun B => by unfold Good; tauto)
  exact (a.event_or hz (P := fun B => ¬Good c r n (B ∪ D)) (F := fun B => m < (B ∪ D).card)
    (G := fun B => ¬Good c r n (B ∪ D) ∧ (B ∪ D).card ≤ m) fun _ h =>
      or_iff_not_imp_left.mpr fun hh => ⟨h,le_of_not_gt hh⟩).trans (add_le_add le_rfl hu)

end Dyson.Puncture
