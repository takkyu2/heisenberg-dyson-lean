module
public import Dyson.Core.Ports.Reduction

@[expose] public section
noncomputable section
namespace Dyson.Core.Pin
open Finset Matrix Network Exposure HalfPlane Ports
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {a : Board α} {B S : Finset α} {x y : α} {z : ℝ} {d : Trial α Ω}

theorem no_loops (a : Board α) : Acyclic (arrow a) ↔ covered a = ∅ := by
  constructor
  · intro h
    have hc : Candidate a ∅ (covered a) := candidate_captured _ _
    apply eq_empty_of_forall_notMem
    intro i hi
    exact h (↑(covered a)) ⟨i,hi⟩ fun j hj =>
      ⟨_,hc.stays _ hj,(arrow_ne _ _ _).mpr ⟨hc.2.2 _ hj,rfl⟩⟩
  · rintro he T ⟨i,hi⟩ hs
    let U := univ.filter (· ∈ T)
    have hem (j : α) : j ∈ U ↔ j ∈ T := by simp [U]
    have hop {j} (hj : j ∈ U) : clear a j ∧ a.2 j ∈ U := by
      obtain ⟨k,hk,hh⟩ := hs j ((hem j).mp hj)
      obtain ⟨hc,rfl⟩ := (arrow_ne _ _ _).mp hh
      exact ⟨hc,(hem _).mpr hk⟩
    have hc : Candidate a ∅ U := by
      refine ⟨disjoint_empty_right _,?_,fun _ hj => (hop hj).1⟩
      apply eq_of_subset_of_card_le _ (by rw [Exposure.image,card_image_of_injective _ a.2.injective])
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact (hop hx).2
    have hh : i ∈ covered a := hc.sub ((hem _).mpr hi)
    exact notMem_empty _ (he ▸ hh)

theorem seal_exact (h : Candidate a ∅ B) :
    (1-arrow a * arrow (stop B)).det = if covered a = B then 1 else 0 := by
  rw [← discard_arrow,det_indicator (arrow_routing _),no_loops,covered,h.remaining,
    sdiff_eq_empty_iff_subset,covered]
  simp only [show (captured a ∅ ⊆ B) ↔ (captured a ∅ = B) from
    ⟨fun he => Subset.antisymm he h.sub,fun he => he.le⟩]

def mark (a : Board α) (B : Finset α) := if Candidate a ∅ B then Frozen a B else 0

theorem mark_pos (a : Board α) (B : Finset α) : 0 ≤ mark a B := by
  unfold mark; split; exact Frozen_nonneg _ _; exact le_rfl

theorem mark_seen {b : Board α} (h : Seen B a b) : mark a B = mark b B := by
  simp only [mark,h.candidate,h.frozen]

theorem seal_all (a : Board α) (B : Finset α) :
    mark a B * (1-arrow a * arrow (stop B)).det =
      if covered a = B then Exposure.colour a else 0 := by
  by_cases h : Candidate a ∅ B
  · rw [mark,ite_eq_left h,seal_exact h]
    split
    next he =>
      subst B; simp only [covered,frozen_factor,mul_one,empty_union,Exposure.colour]
    rw [mul_zero]
  · have he : covered a ≠ B := fun he => h (he ▸ candidate_captured a ∅)
    simp [mark,h,he]

theorem candidate_extra (a : Board α) (S B : Finset α) :
    Candidate (extra a S) ∅ B ↔ Candidate a ∅ B ∧ Disjoint S B := by
  rw [candidate_iff,extra_form,candidate_iff,disjoint_union_right]
  change Disjoint B ∅ ∧ Exposure.image a B = B ∧ Disjoint B a.1 ∧ Disjoint B S ↔ _
  rw [disjoint_comm (a := B) (b := S)]
  tauto

theorem mark_extra (a : Board α) (S B : Finset α) :
    mark (extra a S) B = if Disjoint S B then mark a B else 0 := by
  have hh : Frozen (extra a S) B = Frozen a B := by rw [extra_form]; rfl
  rw [mark,mark,hh,candidate_extra]
  split_ifs <;> tauto

end Dyson.Core.Pin
