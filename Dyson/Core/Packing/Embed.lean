module
public import Dyson.Core.FreeEnergy.Tensor

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable (e : κ × ι ↪ α)

abbrev Rest := {i : α // i ∉ Set.range e}

def extend : (κ × ι) ⊕ Rest e ≃ α :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl fun i => i ∈ Set.range e)

def layout : Spin α ≃ (κ → Spin ι) × Spin (Rest e) :=
  ((Equiv.arrowCongr (extend e).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool)).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))

omit [Fintype α] [DecidableEq ι] [DecidableEq κ] in
theorem layout_fst (σ : Spin α) (k : κ) (i : ι) : (layout e σ).1 k i = σ (e (k,i)) := rfl

omit [Fintype α] [DecidableEq ι] [DecidableEq κ] in
theorem layout_snd (σ : Spin α) (i : Rest e) : (layout e σ).2 i = σ i.val := rfl

def pack : Mat (κ → Spin ι) →ₐ[ℂ] Op α :=
  (reindexAlgEquiv ℂ ℂ (layout e).symm).toAlgHom.comp (left (Spin (Rest e)))

theorem pack_h {A : Mat (κ → Spin ι)} (ha : A.IsHermitian) : (pack e A).IsHermitian :=
  reindex_h _ (left_h _ ha)

theorem pack_apply (A : Mat (κ → Spin ι)) (σ τ : Spin α) :
    pack e A σ τ = A (layout e σ).1 (layout e τ).1 *
      if (layout e σ).2 = (layout e τ).2 then 1 else 0 := rfl

theorem log_shift {A B : Mat (κ → Spin ι)} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    logZ (pack e A) - logZ (pack e B) = logZ A - logZ B := by
  have hi (X : Mat (κ → Spin ι)) (hx : X.IsHermitian) :
      logZ (pack e X) = logZ X + logZ (0 : Mat (Spin (Rest e))) := by
    change logZ (reindexAlgEquiv ℂ ℂ _ (left _ X)) = _
    rw [logZ_reindex,← separated_log hx isHermitian_zero,map_zero,add_zero]
  rw [hi _ ha,hi _ hb,add_sub_add_right_eq_sub]

omit [Fintype α] [DecidableEq ι] [DecidableEq κ] in
theorem layout_eq (σ τ : Spin α) (k : κ) (P : ι → Prop) :
    (∀ x, (∀ a, x = e (k,a) → P a) → σ x = τ x) ↔
      (∀ a, P a → (layout e σ).1 k a = (layout e τ).1 k a) ∧
      (∀ j, j ≠ k → (layout e σ).1 j = (layout e τ).1 j) ∧
      (layout e σ).2 = (layout e τ).2 := by
  constructor
  · intro h
    refine ⟨fun i hi => h (e (k,i)) (by simpa),fun j hj => ?_,?_⟩
    · funext i; exact h (e (j,i)) (by simp [hj])
    funext i
    exact h i.val (fun a ha => False.elim (i.property ⟨_,ha.symm⟩))
  rintro ⟨ha,hj,h0⟩ x h
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨j,i⟩,rfl⟩ := hx
    by_cases h' : j = k
    · subst j; exact ha i (h i rfl)
    exact congrFun (hj j h') i
  exact congrFun h0 (⟨x,hx⟩ : Rest e)

theorem pack_place (k : κ) (i : ι) (T : Two) :
    pack e (place k (place i T)) = place (e (k,i)) T := by
  ext σ τ
  have he : (∀ x, x ≠ e (k,i) → σ x = τ x) ↔
      (∀ a, a ≠ i → (layout e σ).1 k a = (layout e τ).1 k a) ∧
      (∀ j, j ≠ k → (layout e σ).1 j = (layout e τ).1 j) ∧
      (layout e σ).2 = (layout e τ).2 :=
    (show (∀ x, x ≠ e (k,i) → σ x = τ x) ↔
      ∀ x, (∀ a, x = e (k,a) → a ≠ i) → σ x = τ x by
      refine forall_congr' fun x => imp_congr_left ?_
      exact ⟨fun h a h' ha => h (ha ▸ h'), fun h h' => h i h' rfl⟩).trans (layout_eq e σ τ k _)
  simp only [pack_apply,place_apply,Finset.prod_boole,mem_erase,mem_univ,and_true,
    he,mul_ite,mul_one,mul_zero]
  simp only [layout_fst]
  by_cases h : (layout e σ).2 = (layout e τ).2
  · by_cases hh : ∀ j, j ≠ k → (layout e σ).1 j = (layout e τ).1 j <;> simp only [h,hh,
        and_true,↓reduceIte,and_false]
    rw [ite_eq_left hh]
    exact if_congr (and_iff_left hh).symm rfl rfl
  · simp only [h, ↓reduceIte,and_false]

end Dyson.Core.Packing
