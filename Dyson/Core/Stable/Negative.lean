module
public import Dyson.Core.Stable.Avoid

/-! Negative dependence in the cycle-weighted cut ensemble. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def total (w : Equiv.Perm α → ℝ) (P : Finset α) :=
  ∑ σ, w σ * factor σ P

def event (w : Equiv.Perm α → ℝ) (P : Finset α) (p : Equiv.Perm α → Prop) :=
  ∑ σ, if p σ then w σ * factor σ P else 0

def prob (w : Equiv.Perm α → ℝ) (P : Finset α) (p : Equiv.Perm α → Prop) :=
  event w P p / total w P

def fraction (w : Equiv.Perm α → ℝ) (P T : Finset α) :=
  (∑ j ∈ T, prob w P (fun σ => j ∈ reached σ P T)) / T.card

variable {w : Equiv.Perm α → ℝ} {P T : Finset α}

omit [DecidableEq α] in
theorem factor_ge (σ : Equiv.Perm α) (P : Finset α) : 1 ≤ factor σ P :=
  one_le_pow₀ (by norm_num)

omit [DecidableEq α] in
theorem factor_pos (σ : Equiv.Perm α) (P : Finset α) : 0 < factor σ P :=
  zero_lt_one.trans_le (factor_ge _ _)

theorem total_ge (hw : ∀ σ, 0 ≤ w σ) (P : Finset α) : ∑ σ, w σ ≤ total w P :=
  sum_le_sum fun σ _ => le_mul_of_one_le_right (hw σ) (factor_ge _ _)

theorem event_nonneg (hw : ∀ σ, 0 ≤ w σ) (P : Finset α) (p : Equiv.Perm α → Prop) :
    0 ≤ event w P p := by
  unfold event
  refine sum_nonneg fun σ _ => ?_
  split
  · exact mul_nonneg (hw σ) (factor_pos _ _).le
  · exact le_rfl

omit [Fintype α] in
theorem right_mono {U V : Finset α} : right U ⊆ right V ↔ U ⊆ V := by
  refine ⟨fun h i hi => ?_,fun h => image_mono _ h⟩
  have he : (Sum.inr i : α ⊕ α) ∈ V.image Sum.inr := h (mem_image_of_mem _ hi)
  simpa using he

theorem reached_mass (w : Equiv.Perm α → ℝ) (ht : T ⊆ P) (S : Finset α) :
    hit (weight w P T) (external P) (right S) =
      event w P (fun σ => S ⊆ reached σ P T) := by
  rw [hit,Fintype.sum_prod_type,event]
  refine sum_congr rfl fun σ _ => ?_
  let c := if S ⊆ reached σ P T then w σ else 0
  have he (U : Finset α) : (if right S ⊆ external P (σ,U) then weight w P T (σ,U) else 0)
      = if Agrees P T (σ,U) then c else 0 := by
    by_cases h : Agrees P T (σ,U)
    · have ha : external P (σ,U) = right (reached σ P T) := congrArg right (reached_eq h ht)
      simp [weight,h,ha,right_mono,c]
    · simp [weight,h]
  simp only [he,← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,colour_count σ ht]
  by_cases hx : S ⊆ reached σ P T <;> simp [hx,c,factor,mul_comm]

theorem reached_total (w : Equiv.Perm α → ℝ) (ht : T ⊆ P) :
    hit (weight w P T) (external P) ∅ = total w P := by
  simpa [right,event,total] using reached_mass w ht ∅

theorem reached_single (w : Equiv.Perm α → ℝ) (ht : T ⊆ P) (j : α) :
    hit (weight w P T) (external P) {Sum.inr j} =
      event w P (fun σ => j ∈ reached σ P T) := by
  simpa [right] using reached_mass w ht {j}

theorem weight_nonneg (hw : ∀ σ, 0 ≤ w σ) (P T : Finset α) (m : Sample α) :
    0 ≤ weight w P T m := by
  rw [weight]; split
  · exact hw _
  · exact le_rfl

theorem negative (h : Stable (symbol w)) (hw : ∀ σ, 0 ≤ w σ)
    (hp : 0 < ∑ σ, w σ) (ht : T ⊆ P) :
    prob w P (fun σ => reached σ P T = T) ≤
      ∏ j ∈ T, prob w P (fun σ => j ∈ reached σ P T) := by
  have he : 0 < hit (weight w P T) (external P) ∅ := by
    rw [reached_total w ht]; exact hp.trans_le (total_ge hw _)
  have ha := hit_product (output_stable h P T) (weight_nonneg hw P T) he (right T)
  have hb : (fun σ => T ⊆ reached σ P T) = (fun σ => reached σ P T = T) := by
    funext σ
    exact propext ⟨fun hs => (eq_of_subset_of_card_le hs (reached_card σ ht).le).symm,
      fun hs => by rw [hs]⟩
  rw [reached_mass w ht,hb,reached_total w ht,right,prod_image Sum.inr_injective.injOn] at ha
  simpa only [reached_single w ht,prob] using ha

theorem negative_mean (h : Stable (symbol w)) (hw : ∀ σ, 0 ≤ w σ)
    (hp : 0 < ∑ σ, w σ) (ht : T ⊆ P) :
    prob w P (fun σ => reached σ P T = T) ≤ fraction w P T ^ T.card := by
  apply (negative h hw hp ht).trans
  exact product_mean T (fun j => prob w P (fun σ => j ∈ reached σ P T))
    (fun _ => div_nonneg (event_nonneg hw _ _) (hp.trans_le (total_ge hw _)).le)

end Dyson.Core.HalfPlane
