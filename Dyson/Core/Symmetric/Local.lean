module
public import Dyson.Core.Layers.Radius

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]

def localGroup (P : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := {π | ∀ i ∉ P, π i = i}
  one_mem' := fun _ _ => rfl
  mul_mem' {π τ} hp ht i hi := by rw [Equiv.Perm.mul_apply,ht i hi,hp i hi]
  inv_mem' {π} hp i hi := π.symm_apply_eq.mpr (hp i hi).symm

abbrev Local (P : Finset α) := ↥(localGroup P)
theorem outside (τ : Local P) (hx : x ∉ P) : τ.val x = x := τ.property x hx

theorem belongs (τ : Local P) (x : α) : τ.val x ∈ P ↔ x ∈ P := by
  constructor
  · intro h
    by_contra hx
    rw [outside τ hx] at h; exact hx h
  · intro h
    by_contra hx
    have he : x = τ.val x := by
      simpa using outside τ⁻¹ hx
    exact hx (he ▸ h)

theorem group_sub (τ : Local P) (h : P ⊆ D) : τ.val ∈ localGroup D :=
  fun _ hi => outside τ (fun he => hi (h he))

def transposition (hx : x ∈ P) (hy : y ∈ P) : Local P :=
  ⟨Equiv.swap x y,fun i hi => Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)⟩

theorem move_subset (hU : U ⊆ P) (hV : V ⊆ P) (he : U.card = V.card) :
    ∃ τ : Local P, U.image τ.val = V := by
  generalize hh : U.card = n at *
  induction n generalizing U V P with
  | zero =>
    exact ⟨1,by simp [card_eq_zero.mp hh,card_eq_zero.mp he.symm]⟩
  | succ n ih =>
    have h : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi'⟩ := h
    obtain ⟨U,hi,rfl⟩ : ∃ T, i ∉ T ∧ U = insert i T :=
      ⟨U.erase i,notMem_erase _ _,(insert_erase hi').symm⟩
    obtain ⟨j,hj⟩ : V.Nonempty := card_pos.mp (by omega)
    let F := transposition (hU (mem_insert_self _ _)) (hV hj)
    have hp : (U.image F.val) ⊆ P.erase j := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      refine mem_erase.mpr ⟨?_,(belongs F v).mpr (hU (mem_insert_of_mem hv))⟩
      change Equiv.swap i j v ≠ j
      intro h
      exact hi (((Equiv.swap i j).injective
        (show Equiv.swap i j v = Equiv.swap i j i by simpa using h)) ▸ hv)
    have hq : V.erase j ⊆ P.erase j := erase_subset_erase _ hV
    rw [card_insert_of_notMem hi] at hh
    obtain ⟨G,hG⟩ := ih hp hq (by rw [card_image_of_injective _ F.val.injective]; omega) (by rw [card_erase_of_mem hj]; omega)
    let H : Local P := ⟨G.val,group_sub G (erase_subset _ _)⟩
    refine ⟨H*F,?_⟩
    have hH : H.val j = j := outside G (notMem_erase _ _)
    rw [image_insert]
    change insert (H.val (Equiv.swap i j i)) (U.image (H.val ∘ F.val)) = V
    rw [Equiv.swap_apply_left,hH,← image_image]
    change insert j ((U.image F.val).image G.val) = V
    rw [hG,insert_erase hj]

theorem fixed_iff (π : Equiv.Perm α) (F : Local P) (U : Finset α) :
    Agrees ∅ ∅ (F.val*π,U) ↔
    Agrees P (P ∩ U) (π,U) ∧ (reached π P (P ∩ U)).image F.val = P ∩ U := by
  rw [avoids_iff]
  have he (x : α) : (F.val * π).symm x = π.symm ((F⁻¹).val x) := rfl
  have hi (x : α) (hx : x ∉ P) : (F.val * π).symm x = π.symm x := by rw [he,outside _ hx]
  have ha (h : Agrees P (P ∩ U) (π,U)) (x : α) :
      x ∈ (reached π P (P ∩ U)).image F.val ↔ x ∈ P ∧ (F.val*π).symm x ∈ U := by
    rw [← reached_eq h (inter_subset_left),in_image,mem_inter,in_image,he]
    exact and_congr_left' (belongs F⁻¹ x)
  constructor
  · rintro ⟨_,h⟩
    have hv : Agrees P (P ∩ U) (π,U) :=
      agrees_of (fun i hi => by simp [hi]) fun i h' => by simpa only [hi i h'] using h i
    refine ⟨hv,?_⟩
    ext i
    rw [ha hv,mem_inter,h i]
  · rintro ⟨h,hf⟩
    refine ⟨by simp,fun i => ?_⟩
    by_cases hp : i ∈ P
    · simpa only [hf,mem_inter,hp,true_and] using ha h i
    · rw [hi i hp]; exact h.free hp

theorem pin_factor (π : Equiv.Perm α) (hT : T ⊆ P) :
    (∑ U : Finset α, if Agrees P T (π,U) then (1:ℝ) else 0) = HalfPlane.factor π P := by
  rw [← Finset.sum_filter,Finset.sum_const,colour_count π hT]
  simp [HalfPlane.factor]

end Dyson.Core.Symmetric
