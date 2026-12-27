module
public import Dyson.Core.Stable.Negative

/-! Adding test pins. A single colouring costs at most two per
added port, with no volume-dependent normalization loss. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {P T : Finset α}
variable {w : Equiv.Perm α → ℝ} {σ : Equiv.Perm α}

omit [DecidableEq α] in
theorem blocked_next {i : α} (h : Blocked σ P i) : Blocked σ P (σ i) := by
  unfold Blocked at *
  have he : orbit (plain σ) (σ i) = orbit (plain σ) i := orbit_perm _ _
  rwa [he]

omit [DecidableEq α] in
theorem blocked_out {i : α} (h : Blocked σ P i) : i ∉ P := fun he =>
  blocked_iff.mp h i he Equiv.Perm.SameCycle.rfl

theorem all_return (h : ∀ i ∈ T, Blocked σ P i) : reached σ (P ∪ T) T = T := by
  have ht : T ⊆ P ∪ T := subset_union_right
  refine eq_of_subset_of_card_le ?_ (reached_card σ ht).ge
  intro j hj
  obtain ⟨hp,hj⟩ := mem_inter.mp hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  refine (mem_union.mp hp).resolve_left (blocked_out (blocked_next ?_))
  rw [mem_trail] at hi
  clear * - h hi
  induction hi with
  | start hi => exact h _ hi
  | step _ _ ih => exact blocked_next ih

theorem available_union (σ : Equiv.Perm α) (P T : Finset α) :
    available σ (P ∪ T) = available σ P \ T.image (orbit (plain σ)) := by
  ext c
  simp only [available,image_union,mem_sdiff,mem_union]
  tauto

theorem factor_anti (σ : Equiv.Perm α) (P T : Finset α) : factor σ (P ∪ T) ≤ factor σ P := by
  rw [factor,factor,available_union]
  exact pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)

theorem factor_loss (σ : Equiv.Perm α) (P T : Finset α) :
    factor σ P ≤ 2^T.card * factor σ (P ∪ T) := by
  rw [factor,factor,← pow_add,available_union]
  apply pow_le_pow_right₀ (by norm_num)
  have he := card_sdiff_add_card_inter (available σ P) (T.image (orbit (plain σ)))
  have hh : (available σ P ∩ T.image (orbit (plain σ))).card ≤ T.card :=
    (card_le_card inter_subset_right).trans card_image_le
  omega

theorem total_anti (hw : ∀ σ, 0 ≤ w σ) (P T : Finset α) : total w (P ∪ T) ≤ total w P :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (factor_anti σ P T) (hw σ)

theorem more_pins (hw : ∀ σ, 0 ≤ w σ) (hp : 0 < ∑ σ, w σ) (P T : Finset α) :
    prob w P (fun σ => ∀ i ∈ T, Blocked σ P i) ≤
      2^T.card * prob w (P ∪ T) (fun σ => reached σ (P ∪ T) T = T) := by
  have h1 := hp.trans_le (total_ge hw P)
  have h2 := hp.trans_le (total_ge hw (P ∪ T))
  rw [prob,prob,mul_div_assoc']
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (event_nonneg hw _ _))
    h2 (total_anti hw P T))
  apply div_le_div_of_nonneg_right _ h1.le
  rw [event,event,Finset.mul_sum]
  refine sum_le_sum fun σ _ => ?_
  by_cases he : ∀ i ∈ T, Blocked σ P i
  · simp only [ite_eq_left he,ite_eq_left (all_return he)]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (factor_loss σ _ _) (hw σ)
  · simp only [ite_eq_right he]
    refine mul_nonneg (by positivity) ?_
    split
    · exact mul_nonneg (hw σ) (factor_pos _ _).le
    · exact le_rfl

/-- Sparse-test avoidance bound for all stable prior laws on permutations.
The pins in P may include inactive external wires. -/
theorem sparse_return (h : Stable (symbol w)) (hw : ∀ σ, 0 ≤ w σ) (hp : 0 < ∑ σ, w σ)
    (P T : Finset α) :
    prob w P (fun σ => ∀ i ∈ T, Blocked σ P i) ≤
      (2 * fraction w (P ∪ T) T) ^ T.card := by
  rw [mul_pow]
  exact (more_pins hw hp P T).trans
    (mul_le_mul_of_nonneg_left (negative_mean h hw hp subset_union_right) (by positivity))

theorem Valid.sparse {A : Network.M (Equiv.Perm α)} (h : Valid A) (P T : Finset α) :
    prob (A 1) P (fun σ => ∀ i ∈ T, Blocked σ P i) ≤
      (2 * fraction (A 1) (P ∪ T) T) ^ T.card :=
  sparse_return (h.stable.row 1) (h.nonneg 1) (by rw [h.total]; exact zero_lt_one) P T

end Dyson.Core.HalfPlane
