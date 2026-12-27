module
public import Dyson.Core.Green

/-! Boundary potentials for the first return in a killed period.
The potential is extended by one on the test set. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix Finset

variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] in
theorem mulVec_positive {X : Matrix α β ℝ} {v : β → ℝ}
    (hx : ∀ i j, 0 ≤ X i j) (hv : ∀ j, 0 ≤ v j) (i : α) : 0 ≤ (X *ᵥ v) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hx i j) (hv j)

theorem Submarkov.sum {U : M α} (h : Submarkov Uᵀ) {v : α → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∑ i, (U *ᵥ v) i ≤ ∑ i, v i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (hv j) (h.total j)

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def source (D I : Type) : D ⊕ I → ℝ := Sum.elim 0 1

def interior (X : M (D ⊕ I)) : D → ℝ := (1-inside X)⁻¹ *ᵥ (leave X *ᵥ 1)

def potential (X : M (D ⊕ I)) : D ⊕ I → ℝ := Sum.elim (interior X) 1

def excess (X : M (D ⊕ I)) : D ⊕ I → ℝ := Sum.elim (interior X) 0

theorem potential_split (X : M (D ⊕ I)) : potential X = source D I + excess X := by
  funext i; cases i <;> simp [potential,source,excess]

omit [Fintype D] [DecidableEq D] [Fintype I] in
theorem blocks (X : M (D ⊕ I)) :
    fromBlocks (inside X) (leave X) (enter X) (outside X) = X := by
  ext i j; cases i <;> cases j <;> rfl

theorem harmonic {X : M (D ⊕ I)} (h : IsUnit (1-inside X).det) :
    X *ᵥ potential X = Sum.elim (interior X) (passage X *ᵥ 1) := by
  have he : (1-inside X) *ᵥ interior X = leave X *ᵥ 1 := by
    rw [interior,Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_iff_eq_add'] at he
  conv_lhs => lhs; rw [← blocks X]
  rw [Matrix.fromBlocks_mulVec]
  change Sum.elim (inside X *ᵥ interior X + leave X *ᵥ 1)
    (enter X *ᵥ interior X + outside X *ᵥ 1) = _
  rw [← he]
  congr 1
  rw [passage,Matrix.add_mulVec,add_comm,interior,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

variable {U : M (D ⊕ I)} {z : ℝ}

theorem int_unit (hz : z ∈ Set.Ico (0:ℝ) 1) (h : Submarkov U) :
    IsUnit (1-inside (z • U)).det := by
  change IsUnit (1-z • inside U).det
  exact (h.restrict Sum.inl Sum.inl Sum.inl_injective).det (by rw [abs_of_nonneg hz.1]; exact hz.2)

theorem potential_nonneg (hz : z ∈ Set.Ico (0:ℝ) 1) (h : Submarkov U) (i : D ⊕ I) :
    0 ≤ potential (z • U) i := by
  cases i with
  | inr i => exact zero_le_one
  | inl i =>
    have he : Below (z • U) (z • U) := (Below.refl h.nonneg).scale hz.1
    have hi := Below.green hz (he.sub Sum.inl Sum.inl)
      (h.restrict Sum.inl Sum.inl Sum.inl_injective)
    exact mulVec_positive hi.nonneg
      (mulVec_positive (he.sub Sum.inl Sum.inr).nonneg (fun _ => zero_le_one)) i

theorem potential_le_one (hz : z ∈ Set.Ico (0:ℝ) 1) (h : Submarkov U) (i : D ⊕ I) :
    potential (z • U) i ≤ 1 := by
  let v := potential (z • U)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ v ⟨i,Finset.mem_univ _⟩
  apply le_trans (hj i (mem_univ _))
  cases j with
  | inr j => exact le_rfl
  | inl j =>
    have he : z*(U *ᵥ v) (Sum.inl j) = v (Sum.inl j) := by
      have hf := congrFun (harmonic (int_unit hz h)) (Sum.inl j)
      rw [Matrix.smul_mulVec] at hf
      exact hf
    have hp (k) : 0 ≤ v k := potential_nonneg hz h k
    have hb := h.abs_mulVec v (Sum.inl j) (hp (Sum.inl j)) (fun k => by
      rw [abs_of_nonneg (hp k)]; exact hj k (mem_univ _))
    by_contra! hf
    exact (lt_irrefl _) ((he.ge.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans hb) hz.1)).trans_lt (mul_lt_of_lt_one_left (by linarith) hz.2))

theorem excess_bounds (hz : z ∈ Set.Ico (0:ℝ) 1) (h : Submarkov U) (i : D ⊕ I) :
    excess (z • U) i ∈ Set.Icc (0:ℝ) 1 := by
  cases i with
  | inr i => exact ⟨le_rfl,zero_le_one⟩
  | inl i => exact ⟨potential_nonneg hz h (Sum.inl i),potential_le_one hz h (Sum.inl i)⟩

theorem excess_sum (hz : z ∈ Set.Ico (0:ℝ) 1) (h : Submarkov U) (ht : Submarkov Uᵀ) :
    ∑ i, excess (z • U) i ≤ (Fintype.card I : ℝ) / (1-z) := by
  let v := potential (z • U)
  have hv (i) : 0 ≤ v i := potential_nonneg hz h i
  have hb (i : D ⊕ I) : excess (z • U) i ≤ ((z • U) *ᵥ v) i := by
    cases i with
    | inl i => rw [harmonic (int_unit hz h)]; exact le_rfl
    | inr i => exact mulVec_positive ((Below.refl h.nonneg).scale hz.1).nonneg hv _
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [Matrix.smul_mulVec] at he
  simp only [Pi.smul_apply,smul_eq_mul, ← Finset.mul_sum] at he
  have hf := he.trans (mul_le_mul_of_nonneg_left (Submarkov.sum ht hv) hz.1)
  have hs : ∑ i, source D I i = (Fintype.card I : ℝ) := by
    simp [Fintype.sum_sum_type,source]
  unfold v at hf
  rw [potential_split] at hf
  simp only [Pi.add_apply,Finset.sum_add_distrib,hs] at hf
  rw [le_div_iff₀ (sub_pos.mpr hz.2)]
  nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) hz.2.le]

end Dyson.Core.Network
