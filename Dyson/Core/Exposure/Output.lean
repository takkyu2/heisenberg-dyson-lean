module
public import Dyson.Core.Exposure.Survival

/-! Close the full trial law, allowing the permutation and the
locations of the killed wires to be correlated. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]

def unitLaw (π : Equiv.Perm α) : Equiv.Perm α → ℝ := Pi.single π 1

theorem unit_symbol (π : Equiv.Perm α) : symbol (unitLaw π) = wires π := by
  funext x; simp [symbol,unitLaw,Pi.single_apply,apply_ite Complex.ofReal]

def term (a : Board α) (P D : Finset α) : Symbol (α ⊕ α) :=
  fun x => intermediate (unitLaw a.2) (P ∪ a.1) P D (hold a.1 x)

theorem term_start (a : Board α) (P : Finset α) (x : α ⊕ α → ℂ) :
    term a P ∅ x = wires 1 (readout a x) := by
  rw [term, initial,unit_symbol,readout_wires]

theorem term_step (a : Board α) (P D : Finset α) {i : α} (hi : i ∉ D) :
    cut P P i (term a P D) = term a P (insert i D) := by
  unfold term
  rw [cut_hold P P a.1 (Subset.refl _)]
  unfold intermediate
  rw [cut_sum]
  simp only [cut_step _ _ _ _ _ hi]

theorem term_end (a : Board α) (P : Finset α) (x : α ⊕ α → ℂ) :
    term a P univ x =
      (factor a.2 (P ∪ a.1):ℂ) * ∏ j ∈ right (survivors P P a), x j := by
  rw [term, completed _ subset_union_left]
  simp [unitLaw,Pi.single_apply, apply_ite Complex.ofReal, survivors,product_hold]

namespace Trial

variable (a : Trial α Ω)

def reweighted (P : Finset α) (r : Ω) :=
  a.wt r * factor (a.wire r).2 (P ∪ (a.wire r).1)

def Z (P : Finset α) := ∑ r, a.reweighted P r

def marked (P : Finset α) (r : Ω) := right (survivors P P (a.wire r))

theorem Z_ge (P : Finset α) : 1 ≤ a.Z P := by
  calc
    1 = ∑ r, a.wt r := a.total.symm
    _ ≤ _ := sum_le_sum fun r _ => le_mul_of_one_le_right (a.pos r) (factor_ge _ _)

theorem Z_pos (P : Finset α) : 0 < a.Z P := zero_lt_one.trans_le (a.Z_ge _)

theorem reweighted_nonneg (P : Finset α) (r : Ω) : 0 ≤ a.reweighted P r :=
  mul_nonneg (a.pos _) (factor_pos _ _).le

theorem trial_stable (P D : Finset α) :
    Stable (fun x => ∑ r, (a.wt r:ℂ)*term (a.wire r) P D x) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [term_start]
    exact a.stable _ (wires_stable 1)
  | @insert i D hi ih =>
    have he := ih.cut P P i
    rw [cut_sum _ _ _ (fun r => a.wt r) (fun r => term (a.wire r) P D)] at he
    simp only [term_step _ _ _ hi] at he
    exact he

theorem marked_stable (P : Finset α) : Stable (mark (a.reweighted P) (a.marked P) ∅) := by
  have h := a.trial_stable P univ
  unfold mark
  simpa only [marked,empty_subset,ite_true,sdiff_empty,term_end,
    reweighted,Complex.ofReal_mul,mul_assoc] using h

theorem hit_all (P : Finset α) : hit (a.reweighted P) (a.marked P) ∅ = a.Z P := by
  simp [hit,Z]

theorem simultaneous (P : Finset α) :
    hit (a.reweighted P) (a.marked P) (right P) / a.Z P ≤
      ((∑ j ∈ P, hit (a.reweighted P) (a.marked P) {Sum.inr j} / a.Z P) / P.card) ^ P.card := by
  have he := hit_mean (a.marked_stable P) (a.reweighted_nonneg P)
    (by rw [a.hit_all]; exact a.Z_pos _) (right P)
  rwa [a.hit_all,right,card_image_of_injective _ Sum.inr_injective,
    sum_image Sum.inr_injective.injOn] at he

end Trial
end Dyson.Core.Exposure
