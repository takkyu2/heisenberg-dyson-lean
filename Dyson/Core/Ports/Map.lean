module
public import Dyson.Core.Exposure.Packing

/-! Relabelling at a cut. Moving the cut changes the endpoints
of stopped paths but preserves which whole cycles meet them. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Ports
open Finset Exposure HalfPlane
open scoped Classical

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def send (e : α ≃ β) (T : Finset α) := T.image e

variable (e : α ≃ β) {S T : Finset α}

omit [DecidableEq α] in
theorem send_equiv (S : Finset α) : send e S = e.finsetCongr S := by
  simp [send,Equiv.finsetCongr_apply,Finset.map_eq_image]

@[simp] theorem send_back (S : Finset α) : send e.symm (send e S) = S := by
  simp [send,image_image]

@[simp] theorem send_forth (S : Finset β) : send e (send e.symm S) = S := by
  simp [send,image_image]

theorem send_inj : Function.Injective (send e) := (show Function.LeftInverse (send e.symm) (send e)
  from send_back e).injective

omit [DecidableEq α] in
@[simp] theorem send_mem {i : α} : e i ∈ send e T ↔ i ∈ T := by
  simp [send]

@[simp] theorem send_union (S T : Finset α) : send e (S ∪ T) = send e S ∪ send e T :=
  image_union _ _

omit [DecidableEq α] in
@[simp] theorem send_empty : send e ∅ = ∅ := image_empty _

omit [DecidableEq α] in
@[simp] theorem send_card (T : Finset α) : (send e T).card = T.card :=
  card_image_of_injective _ e.injective

omit [DecidableEq α] in
@[simp] theorem send_sub : send e S ⊆ send e T ↔ S ⊆ T := by
  refine ⟨fun h i hi => (send_mem e).mp (h ((send_mem e).mpr hi)),fun h => image_mono e h⟩

omit [DecidableEq α] in
@[simp] theorem send_disjoint : Disjoint (send e S) (send e T) ↔ Disjoint S T := by
  rw [disjoint_left,disjoint_left]
  constructor
  · exact fun h i hi ht => h ((send_mem e).mpr hi) ((send_mem e).mpr ht)
  · intro h j hj ht
    obtain ⟨i,rfl⟩ := e.surjective j
    exact h ((send_mem e).mp hj) ((send_mem e).mp ht)

structure Aligned (e : α ≃ β) (a : Board α) (b : Board β) : Prop where
  perm : ∀ x, b.2 (e x) = e (a.2 x)
  stops : ∀ U, image a U = U → (Disjoint U a.1 ↔ Disjoint (send e U) b.1)

variable {e} {a : Board α} {b : Board β}

theorem Aligned.move (h : Aligned e a b) (S : Finset α) :
    image b (send e S) = send e (image a S) := by
  unfold Exposure.image send
  rw [image_image,image_image]
  exact image_congr fun i _ => h.perm i

theorem Aligned.fixed (h : Aligned e a b) (S : Finset α) :
    image b (send e S) = send e S ↔ image a S = S := by rw [h.move,(send_inj e).eq_iff]

theorem candidate_iff (a : Board α) (P S : Finset α) :
    Candidate a P S ↔ Disjoint S P ∧ image a S = S ∧ Disjoint S a.1 := by
  rw [Candidate]
  refine and_congr_right fun _ => and_congr_right fun he => ?_
  constructor
  · intro h
    rw [← he,disjoint_left]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h _ hj
  · intro h i hi
    rw [← he] at h
    exact disjoint_left.mp h (mem_image_of_mem _ hi)

theorem Aligned.candidate (h : Aligned e a b) (P S : Finset α) :
    Candidate b (send e P) (send e S) ↔ Candidate a P S := by
  rw [candidate_iff,candidate_iff,send_disjoint,h.fixed]
  exact and_congr_right fun _ => and_congr_right fun he => (h.stops S he).symm

variable [Fintype α] [Fintype β]

theorem Aligned.captured (h : Aligned e a b) (P : Finset α) :
    Exposure.captured b (send e P) = send e (Exposure.captured a P) := by
  apply Subset.antisymm
  · have he := ((h.candidate P (send e.symm (Exposure.captured b (send e P)))).mp
      (by rw [send_forth]; exact candidate_captured _ _)).sub
    exact (send_forth e _).symm.subset.trans ((send_sub e).mpr he)
  · exact ((h.candidate P _).mpr (candidate_captured _ _)).sub

theorem Aligned.frozen (h : Aligned e a b) (S : Finset α) :
    Frozen b (send e S) = Frozen a S := by
  let A := univ.filter fun U => U ⊆ S ∧ image a U = U
  let B := univ.filter fun U => U ⊆ send e S ∧ image b U = U
  have he : B = send e.finsetCongr A := by
    ext V
    obtain ⟨U,rfl⟩ := e.finsetCongr.surjective V
    rw [send_mem,← send_equiv]
    simp only [A,B,mem_filter,mem_univ,true_and,send_sub,h.fixed]
  exact congrArg Nat.cast (he ▸ send_card e.finsetCongr A : B.card = A.card)

theorem Aligned.factor (h : Aligned e a b) (P : Finset α) :
    HalfPlane.factor b.2 (send e P ∪ b.1) = HalfPlane.factor a.2 (P ∪ a.1) := by
  rw [← frozen_factor,← frozen_factor,h.captured,h.frozen]

omit [Fintype α] [Fintype β] in
theorem Aligned.extra (h : Aligned e a b) (S : Finset α) :
    Aligned e (extra a S) (extra b (send e S)) := by
  simp only [extra_form]
  refine ⟨h.perm,fun U hu => ?_⟩
  rw [disjoint_union_right,disjoint_union_right,h.stops U hu,send_disjoint]

omit [Fintype α] in
theorem rotate (a b : Board α) : Aligned a.2 (Exposure.follow a b) (Exposure.follow b a) := by
  refine ⟨fun i => rfl,fun U hu => ?_⟩
  rw [image_follow] at hu
  change send b.2 (send a.2 U) = U at hu
  change Disjoint U (send b.2 a.1 ∪ b.1) ↔
    Disjoint (send a.2 U) (send a.2 b.1 ∪ a.1)
  have hc := send_disjoint (S := send a.2 U) (T := a.1) b.2
  rw [hu] at hc
  rw [disjoint_union_right,disjoint_union_right,hc,send_disjoint,and_comm]

theorem Aligned.colour (h : Aligned e a b) : Exposure.colour b = Exposure.colour a := by
  simpa only [send_empty,empty_union,Exposure.colour] using h.factor ∅

theorem Aligned.covered (h : Aligned e a b) :
    Exposure.covered b = send e (Exposure.covered a) := by
  simpa only [send_empty,Exposure.covered] using h.captured ∅

end Dyson.Core.Ports
