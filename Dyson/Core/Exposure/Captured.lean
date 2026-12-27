module
public import Dyson.Core.Exposure.Bit

/-! The candidate for revelation is a union of whole cycles avoiding
the pins. Its colour factor is measurable in the revealed record. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {B P : Finset α} {a b : Board α} {i j : α}

def captured (a : Board α) (P : Finset α) :=
  univ.filter (Blocked a.2 (P ∪ a.1))

def Candidate (a : Board α) (P B : Finset α) :=
  Disjoint B P ∧ image a B = B ∧ ∀ i ∈ B, clear a i

def Frozen (a : Board α) (B : Finset α) :=
  ((univ.filter fun U : Finset α => U ⊆ B ∧ image a U = U).card : ℝ)

theorem Frozen_nonneg (a : Board α) (B : Finset α) : 0 ≤ Frozen a B := Nat.cast_nonneg _

omit [DecidableEq α] in
theorem orbit_stays (ha : ∀ i ∈ B, a.2 i ∈ B) (hi : i ∈ B)
    (h : a.2.SameCycle i j) : j ∈ B := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact hi
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ha _ ih

omit [Fintype α] in
theorem Candidate.stays (h : Candidate a P B) (i : α) (hi : i ∈ B) : a.2 i ∈ B :=
  h.2.1 ▸ (show a.2 i ∈ image a B from mem_image_of_mem _ hi)

omit [Fintype α] in
theorem Candidate.avoid (h : Candidate a P B) (hi : i ∈ B) : i ∉ P ∪ a.1 := by
  have he : i ∈ image a B := h.2.1.symm ▸ hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  rw [mem_union]
  exact not_or.mpr ⟨disjoint_left.mp h.1 hi,h.2.2 j hj⟩

theorem Candidate.sub (h : Candidate a P B) : B ⊆ captured a P := by
  intro k hk
  refine mem_filter.mpr ⟨mem_univ _,blocked_iff.mpr ?_⟩
  exact fun j hj he => h.avoid (orbit_stays h.stays hk he.symm) hj

theorem candidate_captured (a : Board α) (P : Finset α) : Candidate a P (captured a P) := by
  have he (i) (hi : i ∈ captured a P) : Blocked a.2 (P ∪ a.1) i := (mem_filter.mp hi).2
  refine ⟨disjoint_left.mpr (fun i hi hp => blocked_out (he _ hi) (mem_union_left _ hp)),?_,
    fun i hi hc => blocked_out (blocked_next (he i hi)) (mem_union_right _ hc)⟩
  apply eq_of_subset_of_card_le _ (by rw [image,card_image_of_injective _ a.2.injective])
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact mem_filter.mpr ⟨mem_univ _,blocked_next (he _ hi)⟩

omit [Fintype α] in
theorem Seen.candidate (h : Seen B a b) : Candidate a P B ↔ Candidate b P B := by
  simp only [Candidate,h.image_eq]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => (h _ hi).2

theorem Seen.frozen (h : Seen B a b) : Frozen a B = Frozen b B := by
  unfold Frozen
  congr 2
  ext U
  simp only [mem_filter,mem_univ,true_and]
  exact and_congr_right fun hu => by
    have he : Seen U a b := fun i hi => h i (hu hi)
    rw [he.image_eq]

theorem frozen_factor (a : Board α) (P : Finset α) :
    Frozen a (captured a P) = factor a.2 (P ∪ a.1) := by
  have he (U : Finset α) : (U ⊆ captured a P ∧ image a U = U) ↔
      Agrees (P ∪ a.1) ∅ (a.2,U) := by
    rw [avoids_iff]
    constructor
    · rintro ⟨hu,hg⟩
      refine ⟨fun i hi hm => (candidate_captured _ _).avoid (hu hm) hi,fun i => ?_⟩
      exact (show i ∈ U ↔ i ∈ image a U by rw [hg]).trans end_image
    · rintro ⟨hd,hg⟩
      have hi : image a U = U := by ext i; rw [end_image]; exact (hg i).symm
      have hs (i) (hi' : i ∈ U) : a.2 i ∈ U :=
        (hg _).mpr (by simpa)
      refine ⟨Candidate.sub (a := a) ?_,hi⟩
      exact ⟨disjoint_left.mpr (fun i hu hp => hd _ (mem_union_left _ hp) hu),hi,
        fun i hu hc => hd _ (mem_union_right _ hc) (hs i hu)⟩
  have hf : (univ.filter fun U => U ⊆ captured a P ∧ image a U = U) =
      univ.filter fun U => Agrees (P ∪ a.1) ∅ (a.2,U) := by ext; simp only [mem_filter,he]
  rw [Frozen,hf,avoids_card]
  simp [factor]

end Dyson.Core.Exposure
