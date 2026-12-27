module
public import Dyson.Core.Condition

/-! Row contractions on finite networks. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix Finset

variable {α β ι : Type} {μ : Expect α}

theorem Prior.add (h : Prior μ) (f g : M α → ℝ) :
    μ (fun X => f X + g X) = μ f + μ g := by
  have he := h.sub f (fun X => 0 - g X)
  rw [h.sub (fun _ => 0) g, h.const] at he
  simpa using he

theorem Prior.sum (h : Prior μ) (s : Finset ι) (f : ι → M α → ℝ) :
    μ (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [h.add (f i) (fun X => ∑ j ∈ s, f j X), ih]

variable [Fintype α] [Fintype β]

structure Submarkov (K : Matrix α β ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  total : ∀ i, ∑ j, K i j ≤ 1

omit [Fintype α] in
theorem Routing.submarkov {X : M β} (h : Routing X) : Submarkov X := by
  classical
  constructor
  · intro i j
    rcases h i with h|⟨k,hk,ho⟩
    · rw [h]
    by_cases he : j = k
    · rw [he,hk]; exact zero_le_one
    · rw [ho _ he]
  · intro i
    rcases h i with h|⟨k,hk,ho⟩
    · simp [h]
    rw [Fintype.sum_eq_single k ho,hk]

theorem Layer.submarkov [DecidableEq α] (a : Layer α) : Submarkov a.kernel where
  nonneg := a.nonneg
  total i := by
    have he := a.prior.sum Finset.univ (fun j X => X i j)
    simp only [a.mean] at he
    rw [← he, ← a.prior.const 1]
    exact a.prior.mono fun X h => h.submarkov.total i

variable {A : Matrix α β ℝ} {B : M α}

omit [Fintype α] in
theorem Submarkov.le_one (h : Submarkov A) (i : α) (j : β) : A i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => h.nonneg i k) (Finset.mem_univ j)).trans (h.total i)

omit [Fintype α] in
theorem Submarkov.abs_mulVec (h : Submarkov A) (v : β → ℝ) (i : α)
    {c : ℝ} (hc : 0 ≤ c) (hv : ∀ j, |v j| ≤ c) : |(A *ᵥ v) i| ≤ c := by
  rw [mulVec,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, A i j * c := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul, abs_of_nonneg (h.nonneg i j)]
      exact mul_le_mul_of_nonneg_left (hv j) (h.nonneg i j))
    _ ≤ c := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hc (h.total i)

omit [Fintype α] in
theorem Submarkov.mul [Fintype ι] {K : Matrix β ι ℝ} (ha : Submarkov A)
    (hk : Submarkov K) : Submarkov (A*K) := by
  constructor
  · exact fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (ha.nonneg i k) (hk.nonneg k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (ha.total i)
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (ha.nonneg i j) (hk.total j)

omit [Fintype α] in
theorem Submarkov.restrict {ι : Type} [Fintype ι] (h : Submarkov A) (f : ι → α)
    (g : ι → β) (hg : Function.Injective g) : Submarkov (A.submatrix f g) := by
  classical
  refine ⟨fun i j => h.nonneg _ _,fun i => ?_⟩
  change ∑ j, A (f i) (g j) ≤ 1
  rw [← Finset.sum_image hg.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h.nonneg _ _)).trans (h.total _)

variable [DecidableEq α]

theorem Submarkov.one : Submarkov (1 : M α) := routing_one.submarkov

theorem Submarkov.pow (h : Submarkov B) (n : ℕ) : Submarkov (B^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Submarkov.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Submarkov.det (h : Submarkov B) {z : ℝ} (hz : |z| < 1) :
    IsUnit (1-z • B).det := by
  rw [isUnit_iff_ne_zero]
  intro he
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => |x k|) ⟨i,mem_univ _⟩
  have hp : 0 < |x j| := lt_of_lt_of_le (abs_pos.mpr hi) (hj _ (mem_univ i))
  have hb := h.abs_mulVec x j hp.le (fun k => hj k (mem_univ _))
  have hf := congrArg (fun v => |v j|) he
  change |x j| = |z * (B *ᵥ x) j| at hf
  rw [abs_mul] at hf
  exact (lt_irrefl |x j|) ((hf.le.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans_lt
    (mul_lt_of_lt_one_left hp hz))

end Dyson.Core.Network
