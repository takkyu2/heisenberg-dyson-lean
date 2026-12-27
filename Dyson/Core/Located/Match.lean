module
public import Dyson.Core.Located.Visit

@[expose] public section
noncomputable section
namespace Dyson.Core.Located
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw Labels Dyson.Core.Geometry Process
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {a : Lift α} {B : Finset α} {l : Filter I} {w : ι → Point}

theorem match_cut (h : ℝ) (S : Finset α) (f : α → α) (g : β → β) (d : α → β)
    {D : Set α} (hd : Set.InjOn d D) (hs : ∀ x ∈ S, x ∈ D)
    (hr : ∀ x ∈ S, ∀ i : Fin r, f^[i.val] x ∈ D)
    (he : ∀ x ∈ S, ∀ i : Fin r, d (f^[i.val] x) = g^[i.val] (d x)) :
    cut h r f S = cut h r g (S.image d) := by
  have hf (x : α) (hx : x ∈ S) : Far r f x ↔ Far r g (d x) :=
    Far.congr fun i => by rw [← he x hx];exact (hd.eq_iff (hr x hx i) (hs x hx)).symm
  have hu : (∃ x ∈ S, Far r f x) ↔ ∃ y ∈ S.image d, Far r g y := by
    constructor
    · rintro ⟨x,hx,h⟩;exact ⟨_,mem_image_of_mem _ hx,(hf x hx).mp h⟩
    rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,(hf _ hx).mpr h⟩
  have hi (T : Finset α) (ht : T ∈ S.image (visit r f)) : ∀ x ∈ T, x ∈ D := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hr _ hx j
  have hm : Set.InjOn (fun T : Finset α => T.image d) ↑(S.image (visit r f)) := by
    intro A hA B hB hh
    change A.image d = B.image d at hh
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := mem_image.mp (hh ▸ mem_image_of_mem d hx : d x ∈ B.image d)
      exact hd (hi _ hB _ hy) (hi _ hA _ hx) he ▸ hy
    intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp (hh.symm ▸ mem_image_of_mem d hx : d x ∈ A.image d)
    exact hd (hi _ hA _ hy) (hi _ hB _ hx) he ▸ hy
  have ht : (S.image d).image (visit r g) =
      (S.image (visit r f)).image fun T => T.image d := by
    rw [image_image,image_image]
    apply image_congr
    intro x hx
    simp only [Function.comp_apply,visit,image_image]
    exact image_congr fun i _ => (he _ hx _).symm
  simp only [cut,hu,ht,prod_image hm]
  split
  · rfl
  exact prod_congr rfl fun T hT => by
    rw [card_image_of_injOn (hd.mono (show (T : Set α) ⊆ D from fun x hx => hi T hT x hx))]

end Dyson.Core.Located
