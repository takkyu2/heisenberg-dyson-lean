module
public import Dyson.Core.Copies
public import Dyson.Core.Bounds

/-! Reindexing a lattice into copies of a cell. This is an exact
factorization for the rewired graph, including the extensive field term. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Matrix Quantum

variable {α κ ι E : Type} [Fintype α] [Fintype ι] [Fintype κ]
  [DecidableEq α] [DecidableEq ι] [DecidableEq κ] [Fintype E]

def groupSpin (e : κ × ι ≃ α) : Spin α ≃ (κ → Spin ι) :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry κ ι Bool)

def blockMap (e : κ × ι ≃ α) := Matrix.reindexAlgEquiv ℂ ℂ (groupSpin e)

omit [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ] in
theorem groupSpin_apply (e : κ × ι ≃ α) (σ : Spin α) (k : κ) (i : ι) :
    groupSpin e σ k i = σ (e (k,i)) := rfl

theorem blockMap_apply (e : κ × ι ≃ α) (A : Op α) (σ τ : Spin α) :
    blockMap e A (groupSpin e σ) (groupSpin e τ) = A σ τ := by
  simp [blockMap, Matrix.coe_reindexAlgEquiv]

omit [Fintype α] [Fintype ι] [Fintype κ] in
theorem groupSpin_swap (e : κ × ι ≃ α) (σ : Spin α) (k j : κ) (a b : ι) :
    groupSpin e (swapSpin (e (k,a)) (e (k,b)) σ) j =
      if j = k then swapSpin a b (groupSpin e σ j) else groupSpin e σ j := by
  funext i
  by_cases hj : j = k
  · subst j
    by_cases ha : i = a
    · subst i; simp [groupSpin_apply, swapSpin]
    by_cases hb : i = b
    · subst i; simp [groupSpin_apply, swapSpin]
    rw [ite_eq_left rfl]
    simp only [groupSpin_apply, swapSpin, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (show e (k,i) ≠ e (k,a) by simp [ha])
        (show e (k,i) ≠ e (k,b) by simp [hb]), Equiv.swap_apply_of_ne_of_ne ha hb]
  · rw [ite_eq_right hj]
    simp only [groupSpin_apply, swapSpin, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (show e (j,i) ≠ e (k,a) by simp [hj])
        (show e (j,i) ≠ e (k,b) by simp [hj])]

omit [Fintype α] [Fintype ι] in
theorem groupSpin_eq (e : κ × ι ≃ α) (σ τ : Spin α) (k : κ) (a b : ι) :
    σ = swapSpin (e (k,a)) (e (k,b)) τ ↔
      groupSpin e σ k = swapSpin a b (groupSpin e τ k) ∧
        ∀ j ∈ Finset.univ.erase k, groupSpin e σ j = groupSpin e τ j := by
  rw [← (groupSpin e).injective.eq_iff]
  constructor
  · intro he
    rw [he, groupSpin_swap, ite_eq_left rfl]
    exact ⟨rfl,fun j hj => by rw [groupSpin_swap, ite_eq_right (Finset.mem_erase.mp hj).1]⟩
  · rintro ⟨hk,hj⟩
    funext j
    rw [groupSpin_swap]
    split
    next h => subst j; exact hk
    next h => exact hj j (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

theorem blockMap_pair (e : κ × ι ≃ α) (k : κ) (a b : ι) :
    blockMap e (pair (e (k,a)) (e (k,b))) = place k (pair a b) := by
  ext x y
  obtain ⟨σ,rfl⟩ := (groupSpin e).surjective x
  obtain ⟨τ,rfl⟩ := (groupSpin e).surjective y
  rw [blockMap_apply, place_apply, Finset.prod_boole]
  simp only [pair, Matrix.of_apply, groupSpin_eq]
  split_ifs <;> simp_all

omit [DecidableEq α] [DecidableEq ι] [DecidableEq κ] in
theorem groupSpin_mag (e : κ × ι ≃ α) (σ : Spin α) :
    mag σ = ∑ k, mag (groupSpin e σ k) := by
  unfold mag
  rw [← Equiv.sum_comp e (fun i => charge (σ i)), Fintype.sum_prod_type, Finset.sum_div]
  rfl

theorem blockMap_Mz (e : κ × ι ≃ α) :
    blockMap e (Mz α) = ∑ k : κ, place k (Mz ι) := by
  ext x y
  obtain ⟨σ,rfl⟩ := (groupSpin e).surjective x
  obtain ⟨τ,rfl⟩ := (groupSpin e).surjective y
  rw [blockMap_apply, Matrix.sum_apply]
  by_cases h : σ = τ
  · subst τ
    simp [place_apply, Mz, groupSpin_mag e]
  rw [Mz, Matrix.diagonal_apply, ite_eq_right h]
  symm
  apply Finset.sum_eq_zero
  intro k _
  rw [place_apply, Finset.prod_boole, Mz, Matrix.diagonal_apply]
  split
  next he =>
    split
    next h' =>
      exfalso
      apply h
      apply (groupSpin e).injective
      funext j
      by_cases hj : j = k
      · subst j; exact he
      · exact h' j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    next => rw [mul_zero]
  next => rw [zero_mul]

theorem blockMap_exponent (e : κ × ι ≃ α) (l r : E → ι) (s h : ℝ) :
    blockMap e (exponentOp (fun p : κ × E => e (p.1,l p.2))
      (fun p => e (p.1,r p.2)) s h) = copies κ (exponentOp l r s h) := by
  simp only [copies, exponentOp, map_add, map_smul, map_sum, blockMap_Mz,
    Finset.sum_add_distrib, ← Finset.smul_sum, Fintype.sum_prod_type, blockMap_pair]

theorem block_logZ (e : κ × ι ≃ α) (l r : E → ι) (s h : ℝ) :
    logZ (exponentOp (fun p : κ × E => e (p.1,l p.2))
      (fun p => e (p.1,r p.2)) s h) = Fintype.card κ * logZ (exponentOp l r s h) := by
  rw [← logZ_reindex (groupSpin e)]
  exact (congrArg logZ (blockMap_exponent e l r s h)).trans
    (copies_logZ (exponentOp_hermitian l r s h))

end Dyson.Core
