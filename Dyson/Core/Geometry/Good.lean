module
public import Dyson.Core.Geometry.Frequency

/-! Good times at a fixed source. The single dense-set exception is
separated from the estimates conditional on a size cutoff. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Exposure
open scoped Classical

variable {L m n r : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω} {z b : ℝ}

def Mobile (c : Point) (r : ℕ) (B : Finset (Site L)) :=
  ∀ x ∈ cube c r, holes B x → reaches (holes B) 20 x

def Good (c : Point) (r n : ℕ) (B : Finset (Site L)) :=
  Mobile c r B ∧ Clean (holes B) c r n ∧ Plenty c n B

def badBound (b : ℝ) (r : ℕ) :=
  vol r * nearBill b + wallBill b r + 4*(nearBill b + wallBill b 20)

theorem SmallTests.mobile (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hl : 82 < L) (c : Point) (r : ℕ) :
    a.event z (fun B => ¬Mobile c r B ∧ B.card ≤ m) ≤ vol r * nearBill b := by
  have he (B : Finset (Site L)) (hb : ¬Mobile c r B ∧ B.card ≤ m) :
      ∃ i ∈ cube c r, stuck i 20 B ∧ B.card ≤ m := by
    obtain ⟨hh,hm⟩ := hb
    unfold Mobile at hh; push Not at hh
    obtain ⟨i,hi,ho,he⟩ := hh
    exact ⟨i,hi,⟨ho,he⟩,hm⟩
  apply (a.event_union hz _ (fun i B => stuck i 20 B ∧ B.card ≤ m) he).trans
  exact (sum_le_card_nsmul _ _ _ (fun i _ => h.near_stuck hz hl i)).trans_eq
    (by rw [nsmul_eq_mul,card_real])

theorem SmallTests.failure (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : wallRate b ≤ debit) (hl : 3*width n < L) (hl' : 82 < L)
    (hm : 4*m ≤ Fintype.card (Site L)) (c : Point) (r : ℕ) :
    a.event z (fun B => ¬Good c r n B) ≤ a.event z (fun B => m < B.card) + badBound b r := by
  have ht : a.event z (fun B => ¬(Mobile c r B ∧ Clean (holes B) c r n) ∧ B.card ≤ m) ≤
      vol r * nearBill b + wallBill b r := by
    refine le_trans ?_ (add_le_add (h.mobile hz hl' c r) (h.scales hz hb hl c r))
    exact a.event_or hz (fun B => by tauto)
  have hu : a.event z (fun B => ¬Good c r n B ∧ B.card ≤ m) ≤ badBound b r := by
    refine le_trans ?_ (add_le_add ht (h.plenty hz hb hl hl' hm c))
    exact a.event_or hz (fun B => by unfold Good; tauto)
  exact (a.event_or hz (P := fun B => ¬Good c r n B) (F := fun B => m < B.card)
    (G := fun B => ¬Good c r n B ∧ B.card ≤ m) fun _ h =>
      or_iff_not_imp_left.mpr fun hh => ⟨h,le_of_not_gt hh⟩).trans (add_le_add le_rfl hu)

def sample (c : Point) (n : ℕ) (B : Finset (Site L)) :=
  (usable c n B).image (liftAt c)

variable {B : Finset (Site L)} {c : Point}

theorem sample_proj (c : Point) (n : ℕ) (B : Finset (Site L)) :
    (sample c n B).image (proj L) = usable c n B := by
  simp [sample,image_image,Function.comp_def]

theorem sample_reaches (i) (hi : i ∈ sample c n B) : reaches (holes B) (width n) i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hj).2

theorem sample_subset (hr : L ≤ r) : sample c n B ⊆ cube c r := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_cube.mpr ((liftAt_near c j).mono hr)

theorem sample_injective : Set.InjOn (proj L) (sample c n B) := by
  intro i hi j hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  obtain ⟨l,_,rfl⟩ := mem_image.mp hj
  simp only [liftAt_proj]; intro h; rw [h]

theorem Plenty.card (h : Plenty c n B) : Fintype.card (Site L) ≤ 2*(sample c n B).card := by
  unfold Plenty at h
  rwa [← sample_proj,card_image_of_injOn sample_injective] at h

theorem Plenty.enough (h : Plenty c n B) (hr : r ≤ 2*L) :
    (r:ℝ)^3 ≤ 16*((sample c n B).card:ℝ) := by
  have hp := h.card
  rw [volume] at hp
  have ht := Nat.pow_le_pow_left hr 3
  rw [mul_pow] at ht
  exact_mod_cast (show r^3 ≤ 16*(sample c n B).card by omega)

theorem Plenty.cost (h : Plenty c n B) {f : Site L → ℝ} (hf : ∀ i, 0 ≤ f i) :
    average (sample c n B) (f ∘ proj L) ≤ 2 * (∑ i, f i) / Fintype.card (Site L) := by
  have hp : 0 < (Fintype.card (Site L):ℝ) := by positivity
  have hh : (Fintype.card (Site L):ℝ) ≤ 2*((sample c n B).card:ℝ) := by exact_mod_cast h.card
  have hk : 0 < ((sample c n B).card:ℝ) := by linarith
  rw [average,div_le_div_iff₀ hk hp]
  have he : ∑ i ∈ sample c n B, (f ∘ proj L) i ≤ ∑ j, f j := by
    simp only [Function.comp_apply]
    rw [← Finset.sum_image (f := f) sample_injective]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
  exact (mul_le_mul he hh hp.le (sum_nonneg fun _ _ => hf _)).trans_eq (by ring)

end Dyson.Core.Geometry
