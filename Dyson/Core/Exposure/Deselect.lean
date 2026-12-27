module
public import Dyson.Core.Exposure.Captured

/-! Verify the full revelation by a determinant on the remaining
rows. A strict subset of the avoiding cycles has zero contribution. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane
open scoped Classical

def ports (D I : Type) [Fintype I] [DecidableEq I] [DecidableEq D] : Finset (D ⊕ I) :=
  univ.image Sum.inr

variable {α : Type} [Fintype α] [DecidableEq α]
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

omit [Fintype D] in
@[simp] theorem port_mem (i : I) : Sum.inr i ∈ ports D I := by simp [ports]
omit [Fintype D] in
@[simp] theorem inner_mem (d : D) : Sum.inl d ∉ ports D I := by simp [ports]

theorem acyclic_of_empty {a : Board (D ⊕ I)} (h : captured a (ports D I) = ∅) :
    Acyclic (inside (arrow a)) := by
  rintro S ⟨d,hd⟩ hs
  let B := univ.filter (fun d => d ∈ S) |>.image (Sum.inl : D → D ⊕ I)
  have hem (d : D) : Sum.inl d ∈ B ↔ d ∈ S := by simp [B]
  have hop {i} (hi : i ∈ B) : clear a i ∧ a.2 i ∈ B := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,he⟩ := hs x (mem_filter.mp hx).2
    have hr := (arrow_ne a (.inl x) (.inl y)).mp he
    exact ⟨hr.1,hr.2.symm ▸ (hem y).mpr hy⟩
  have hc : Candidate a (ports D I) B := by
    refine ⟨?_,?_,fun _ hi => (hop hi).1⟩
    · refine disjoint_left.mpr fun i hi => ?_
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact inner_mem _
    · apply eq_of_subset_of_card_le _ (by rw [image,card_image_of_injective _ a.2.injective])
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (hop hx).2
  have he := hc.sub ((hem d).mpr hd)
  rw [h] at he
  exact notMem_empty _ he

theorem empty_of_acyclic {a : Board (D ⊕ I)} (h : Acyclic (inside (arrow a))) :
    captured a (ports D I) = ∅ := by
  let B := captured a (ports D I)
  have hc : Candidate a (ports D I) B := candidate_captured _ _
  have he (i : I) (hi : Sum.inr i ∈ B) : False := disjoint_left.mp hc.1 hi (port_mem _)
  have hb : Trapped (inside (arrow a)) {d | Sum.inl d ∈ B} := by
    intro d hd
    have hi := hc.stays _ hd
    have hk := hc.2.2 _ hd
    cases hv : a.2 (Sum.inl d) with
    | inl x => exact ⟨x,show Sum.inl x ∈ B from hv ▸ hi,(arrow_ne _ _ _).mpr ⟨hk,hv⟩⟩
    | inr i => exact False.elim (he i (hv ▸ hi))
  apply Finset.eq_empty_of_forall_notMem
  rintro (d|i) hi
  · exact h _ ⟨d,hi⟩ hb
  · exact he i hi

def discard (a : Board α) (B : Finset α) : Board α := (a.1 ∪ B,a.2)

theorem discard_arrow (a : Board α) (B : Finset α) :
    arrow (discard a B) = arrow a * arrow (stop B) := by
  rw [← arrow_follow]
  simp [follow,stop,discard]

theorem Candidate.remaining {a : Board α} {P B : Finset α} (h : Candidate a P B) :
    captured (discard a B) P = captured a P \ B := by
  ext i
  rw [captured,mem_filter,mem_sdiff,captured,mem_filter]
  simp only [mem_univ,true_and,discard,blocked_iff]
  constructor
  · intro he
    refine ⟨fun j hj => he _ (by simp at hj ⊢; tauto),fun hi =>
      he i (by simp [hi]) Equiv.Perm.SameCycle.rfl⟩
  · rintro ⟨he,hi⟩ j hj hs
    rw [← union_assoc] at hj
    exact (mem_union.mp hj).elim (fun hk => he j hk hs)
      (fun hk => hi (orbit_stays h.stays hk hs))

theorem complete_iff {a : Board (D ⊕ I)} {B : Finset (D ⊕ I)}
    (h : Candidate a (ports D I) B) :
    Acyclic (inside (arrow (discard a B))) ↔ captured a (ports D I) = B := by
  constructor
  · intro he
    have ha := empty_of_acyclic he
    rw [h.remaining,Finset.sdiff_eq_empty_iff_subset] at ha
    exact Subset.antisymm ha h.sub
  · intro he
    apply acyclic_of_empty
    rw [h.remaining,he,sdiff_self]; rfl

theorem complete_indicator {a : Board (D ⊕ I)} {B : Finset (D ⊕ I)}
    (h : Candidate a (ports D I) B) :
    clearCut (arrow a * arrow (stop B)) =
      if captured a (ports D I) = B then 1 else 0 := by
  rw [← discard_arrow]
  simp only [clearCut,complete_iff h]

end Dyson.Core.Exposure
