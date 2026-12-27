module
public import Dyson.Core.Exposure.Packing

/-! Union and counting bounds for exceptional events. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure.Trial
open Finset
open scoped Classical

variable {α Ω ι : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
variable (a : Trial α Ω) {z : ℝ} {F G P : Finset α → Prop}

theorem event_nonneg (hz : z ∈ Set.Icc (0:ℝ) 1) (F : Finset α → Prop) :
    0 ≤ a.event z F := by
  unfold event
  exact a.statistic_nonneg hz fun _ => by split <;> norm_num

theorem event_or (hz : z ∈ Set.Icc (0:ℝ) 1) (h : ∀ B, P B → F B ∨ G B) :
    a.event z P ≤ a.event z F + a.event z G := by
  unfold event
  rw [← statistic_add]
  apply a.statistic_mono hz
  intro B
  specialize h B
  split_ifs <;> first | (solve | norm_num) | tauto

theorem event_small (z : ℝ) (T : Finset α) (m : ℕ) :
    a.event z (fun B => T ⊆ B ∧ B.card ≤ m) = a.small z T m := by
  unfold event small
  exact congrArg (a.statistic z) (funext fun _ => by congr 1)

theorem event_count (hz : z ∈ Set.Icc (0:ℝ) 1) (T : Finset ι) (E : ι → Finset α → Prop)
    {d : ℝ}
    (h : ∀ B, P B → d ≤ ((T.filter fun i => E i B).card:ℝ)) :
    d * a.event z P ≤ ∑ i ∈ T, a.event z (E i) := by
  unfold event
  rw [statistic_scale,← statistic_sum]
  apply a.statistic_mono hz
  intro B
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  split
  next he => rw [mul_one]; exact h _ he
  next => rw [mul_zero]; positivity

theorem event_count_bound [Nonempty α] (hz : z ∈ Set.Icc (0:ℝ) 1)
    (E : α → Finset α → Prop) {u : ℝ} (hu : ∀ i, a.event z (E i) ≤ u)
    (h : ∀ B, P B → Fintype.card α ≤ 4 * (univ.filter fun i => E i B).card) :
    a.event z P ≤ 4*u := by
  have ht (B) (hb : P B) : (Fintype.card α:ℝ)/4 ≤
      ((univ.filter fun i => E i B).card:ℝ) := by
    have he : (Fintype.card α:ℝ) ≤ 4 * ((univ.filter fun i => E i B).card:ℝ) := by
      exact_mod_cast h _ hb
    linarith
  have hh := (a.event_count hz univ E ht).trans
    (sum_le_card_nsmul _ _ _ (fun i _ => hu i))
  rw [card_univ,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card α by positivity)
  linarith

end Dyson.Core.Exposure.Trial
