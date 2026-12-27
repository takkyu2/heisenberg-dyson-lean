module
public import Dyson.Core.Stable.Soft

/-! The law after averaging the soft pins. A soft pin at a test
location is encountered before the return can be counted. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Function Finset Complex

variable {α : Type} [Fintype α] [DecidableEq α] {P T : Finset α}

theorem completed (w : Equiv.Perm α → ℝ) (ht : T ⊆ P) (x : α ⊕ α → ℂ) :
    intermediate w P T univ x =
      ∑ σ, ((w σ * factor σ P:ℝ):ℂ) * ∏ j ∈ reached σ P T, x (.inr j) := by
  rw [intermediate,Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  let c := (w σ:ℂ) * ∏ j ∈ reached σ P T, x (.inr j)
  have he (U : Finset α) :
      (w σ:ℂ) * partialTerm P T U (ends (σ,U)) univ x =
        if Agrees P T (σ,U) then c else 0 := by
    rw [final_term P T (σ,U)]
    split
    next h =>
      have ha : external P (σ,U) = right (reached σ P T) := congrArg right (reached_eq h ht)
      rw [ha,right,prod_image Sum.inr_injective.injOn]
    next => rw [mul_zero]
  change (∑ U : Finset α, (w σ:ℂ) * partialTerm P T U (ends (σ,U)) univ x) = _
  simp only [he, ← Finset.sum_filter, sum_const,nsmul_eq_mul,colour_count σ ht]
  simp [factor,c]
  ring

omit [Fintype α] in
theorem product_hold (U S : Finset α) (x : α ⊕ α → ℂ) :
    ∏ j ∈ U, hold S x (.inr j) = ∏ j ∈ right (U \ S), x j := by
  rw [right, Finset.prod_image Sum.inr_injective.injOn]
  have he : U \ S = U.filter (fun i => i ∉ S) := by ext; simp
  rw [he,Finset.prod_filter]
  simp [hold]

abbrev SoftSample (α : Type) := Finset α × Equiv.Perm α

def softWeight (z : ℝ) (w : Equiv.Perm α → ℝ) (P : Finset α) (m : SoftSample α) : ℝ :=
  draw z univ m.1 * (w m.2 * factor m.2 (P ∪ m.1))

def survivors (P T : Finset α) (m : SoftSample α) : Finset α :=
  reached m.2 (P ∪ m.1) T \ m.1

theorem closed_mean (z : ℝ) (w : Equiv.Perm α → ℝ) (ht : T ⊆ P) :
    mixed z w P T univ = mark (softWeight z w P) (right ∘ survivors P T) ∅ := by
  funext x
  rw [mixed,mark,Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [completed w (ht.trans (subset_union_left (s₂ := S))),Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [empty_subset,ite_true,Function.comp_apply,sdiff_empty,softWeight,
    survivors,ofReal_mul,mul_assoc,product_hold]

theorem soft_stable {z : ℝ} {w : Equiv.Perm α → ℝ} (h : Stable (symbol w))
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : T ⊆ P) :
    Stable (mark (softWeight z w P) (right ∘ survivors P T) ∅) := by
  rw [← closed_mean z w ht]
  exact mixed_stable h hz ht _

theorem soft_nonneg {z : ℝ} {w : Equiv.Perm α → ℝ} (hw : ∀ σ, 0 ≤ w σ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (P : Finset α) (m : SoftSample α) :
    0 ≤ softWeight z w P m := mul_nonneg (draw_nonneg hz _ _)
      (mul_nonneg (hw _) (factor_pos _ _).le)

def softTotal (z : ℝ) (w : Equiv.Perm α → ℝ) (P : Finset α) :=
  ∑ m, softWeight z w P m

theorem soft_total {z : ℝ} {w : Equiv.Perm α → ℝ} (hw : ∀ σ, 0 ≤ w σ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (P : Finset α) :
    ∑ σ, w σ ≤ softTotal z w P := by
  have he : (∑ S, draw z univ (S : Finset α)) = 1 := by
    simpa only [powerset_univ] using draw_total z (univ : Finset α)
  rw [softTotal,Fintype.sum_prod_type]
  conv_lhs => rw [← one_mul (∑ σ, w σ), ← he, Finset.sum_mul]
  exact sum_le_sum fun S _ => by
    rw [Finset.mul_sum]
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (hw σ) (factor_ge _ _)) (draw_nonneg hz _ _)

end Dyson.Core.HalfPlane
