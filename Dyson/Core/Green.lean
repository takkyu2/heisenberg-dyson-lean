module
public import Dyson.Core.Submarkov

/-! Convergent Green functions and entrywise comparison with killing.
No assumption of reversibility. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix Finset

variable {α β ι : Type}

def Below (X Y : Matrix α β ℝ) := ∀ i j, X i j ∈ Set.Icc 0 (Y i j)

namespace Below
variable {X Y Z : Matrix α β ℝ} {X' Y' : Matrix β ι ℝ}

theorem refl (h : ∀ i j, 0 ≤ X i j) : Below X X := fun i j => ⟨h i j,le_rfl⟩

theorem nonneg (h : Below X Y) (i : α) (j : β) : 0 ≤ X i j := (h i j).1

theorem top (h : Below X Y) (i : α) (j : β) : 0 ≤ Y i j := (h i j).1.trans (h i j).2

theorem trans (h : Below X Y) (k : Below Y Z) : Below X Z :=
  fun i j => ⟨(h i j).1,(h i j).2.trans (k i j).2⟩

theorem sub {γ δ : Type} (h : Below X Y) (u : γ → α) (v : δ → β) :
    Below (X.submatrix u v) (Y.submatrix u v) := fun i j => h (u i) (v j)

theorem mul [Fintype β] (h : Below X Y) (k : Below X' Y') : Below (X*X') (Y*Y') :=
  fun i j => ⟨sum_nonneg fun r _ => mul_nonneg (h.nonneg i r) (k.nonneg r j),
    sum_le_sum fun r _ => mul_le_mul (h i r).2 (k r j).2 (k.nonneg r j) (h.top i r)⟩

theorem add {U V : Matrix α β ℝ} (h : Below X Y) (k : Below U V) :
    Below (X+U) (Y+V) :=
  fun i j => ⟨add_nonneg (h.nonneg _ _) (k.nonneg _ _),add_le_add (h i j).2 (k i j).2⟩

theorem scale (h : Below X Y) {z : ℝ} (hz : 0 ≤ z) : Below (z • X) (z • Y) :=
  fun i j => ⟨mul_nonneg hz (h.nonneg _ _),mul_le_mul_of_nonneg_left (h i j).2 hz⟩

variable [Fintype α] [DecidableEq α] {A B : M α}

theorem pow (h : Below A B) (n : ℕ) : Below (A^n) (B^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Below.refl Submarkov.one.nonneg
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem powers {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (h : Below A (z • B)) (k : Submarkov B) (i j : α) :
    Summable (fun n : ℕ => (A^n) i j) := by
  apply Summable.of_nonneg_of_le (fun n => (h.pow n).nonneg i j) _
    (hasSum_geometric_of_lt_one hz.1 hz.2).summable
  intro n
  apply (h.pow n i j).2.trans
  rw [smul_pow, Matrix.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_right (pow_nonneg hz.1 _) ((k.pow n).le_one i j)

end Below

variable [Fintype α] [DecidableEq α] {A B : M α}

theorem neumann (h : ∀ i j, Summable (fun n : ℕ => (A^n) i j)) :
    IsUnit (1-A).det ∧ ∀ i j, HasSum (fun n : ℕ => (A^n) i j) ((1-A)⁻¹ i j) := by
  let G : M α := Matrix.of fun i j => ∑' n : ℕ, (A^n) i j
  have hg (i j : α) : HasSum (fun n : ℕ => (A^n) i j) (G i j) := (h i j).hasSum
  have he : (1-A)*G = 1 := by
    rw [Matrix.sub_mul,one_mul]
    ext i j
    have h1 := (hasSum_nat_add_iff' 1).mpr (hg i j)
    have h2 := hasSum_sum (s := Finset.univ) (fun k _ => (hg k j).mul_left (A i k))
    simp only [Finset.sum_range_one, pow_zero,pow_succ', Matrix.mul_apply] at h1
    change G i j - ∑ k, A i k * G k j = _
    rw [← h1.unique h2,sub_sub_cancel]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hd
  have hu : IsUnit (1-A).det := by
    rw [isUnit_iff_ne_zero]; intro h0; simp [h0] at hd
  have hi := Matrix.nonsing_inv_mul_cancel_left _ G hu
  rw [he,Matrix.mul_one] at hi
  exact ⟨hu,by rw [hi]; exact hg⟩

theorem Below.green {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (h : Below A (z • B)) (k : Submarkov B) :
    Below (1-A)⁻¹ (1-z • B)⁻¹ := by
  have ha := (neumann (Below.powers hz h k)).2
  have hb := (neumann (Below.powers hz (Below.refl h.top) k)).2
  intro i j
  rw [← (ha i j).tsum_eq, ← (hb i j).tsum_eq]
  exact ⟨tsum_nonneg fun n => (h.pow n).nonneg _ _,
    (ha i j).summable.tsum_le_tsum (fun n => (h.pow n i j).2) (hb i j).summable⟩

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem Below.passage {X U : M (D ⊕ I)} {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (h : Below X (z • U)) (k : Submarkov U) :
    Below (passage X) (passage (z • U)) := by
  have he : Below (inside X) (z • inside U) := h.sub Sum.inl Sum.inl
  have hd := Below.green hz he (k.restrict Sum.inl Sum.inl Sum.inl_injective)
  exact (h.sub Sum.inr Sum.inr).add (((h.sub Sum.inr Sum.inl).mul hd).mul (h.sub Sum.inl Sum.inr))

theorem conditioned_le {a : Layer (D ⊕ I)} {U : M (D ⊕ I)} {z : ℝ}
    (hz : z ∈ Set.Ico (0:ℝ) 1) (h : Below a.kernel (z • U)) (k : Submarkov U) (i j : I) :
    conditioned a (fun X => first X i j) ≤ passage (z • U) i j := by
  have hp : 0 < success a := by
    refine lt_of_le_of_ne (success_nonneg _) (Ne.symm ?_)
    rw [success_det]
    exact isUnit_iff_ne_zero.mp (neumann (Below.powers hz (h.sub Sum.inl Sum.inl)
      (k.restrict Sum.inl Sum.inl Sum.inl_injective))).1
  rw [conditioned_first _ hp]
  exact (Below.passage hz h k i j).2

end Dyson.Core.Network
