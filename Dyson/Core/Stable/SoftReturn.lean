module
public import Dyson.Core.Stable.ClosedMean

/-! Sparse-test negative dependence for a fully integrated independent
Bernoulli seam, allowing arbitrary other hard pins. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Function Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {z : ℝ}
variable {w : Equiv.Perm α → ℝ} {P T : Finset α}

def softEvent (z : ℝ) (w : Equiv.Perm α → ℝ) (P : Finset α) (p : SoftSample α → Prop) :=
  ∑ m, if p m then softWeight z w P m else 0

def softProb (z : ℝ) (w : Equiv.Perm α → ℝ) (P : Finset α) (p : SoftSample α → Prop) :=
  softEvent z w P p / softTotal z w P

def softFraction (z : ℝ) (w : Equiv.Perm α → ℝ) (P T : Finset α) :=
  (∑ j ∈ T, softProb z w P (fun m => j ∈ survivors P T m)) / T.card

def AllBlocked (P T : Finset α) (m : SoftSample α) :=
  ∀ i ∈ T, Blocked m.2 (P ∪ m.1) i

theorem soft_negative (h : Stable (symbol w)) (hw : ∀ σ, 0 ≤ w σ) (hp : 0 < ∑ σ, w σ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : T ⊆ P) :
    softProb z w P (fun m => T ⊆ survivors P T m) ≤ softFraction z w P T ^ T.card := by
  have he : hit (softWeight z w P) (right ∘ survivors P T) ∅ = softTotal z w P := by
    simp [hit,softTotal]
  have hf (S : Finset α) : hit (softWeight z w P) (right ∘ survivors P T) (right S) =
      softEvent z w P (fun m => S ⊆ survivors P T m) := by
    unfold hit softEvent
    exact sum_congr rfl fun m _ => by simp [right_mono]
  have ha (i : α) : hit (softWeight z w P) (right ∘ survivors P T) {Sum.inr i} =
      softEvent z w P (fun m => i ∈ survivors P T m) := by simpa [right] using hf {i}
  have hb := hit_mean (soft_stable h hz ht) (soft_nonneg hw hz P)
    (by rw [he]; exact hp.trans_le (soft_total hw hz _)) (right T)
  rw [hf,he,right,sum_image Sum.inr_injective.injOn,card_image_of_injective _ Sum.inr_injective] at hb
  simpa only [ha,softProb,softFraction] using hb

theorem survivors_full {m : SoftSample α} (h : AllBlocked P T m) :
    T ⊆ survivors (P ∪ T) T m := by
  have he : (P ∪ T) ∪ m.1 = (P ∪ m.1) ∪ T := by ext; simp; tauto
  rw [survivors, he, all_return h]
  exact fun i hi => mem_sdiff.mpr ⟨hi,fun hs => blocked_out (h i hi) (mem_union_right _ hs)⟩

theorem soft_anti (hw : ∀ σ, 0 ≤ w σ) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P T : Finset α) : softTotal z w (P ∪ T) ≤ softTotal z w P := by
  refine sum_le_sum fun m _ => ?_
  have he : (P ∪ T) ∪ m.1 = (P ∪ m.1) ∪ T := by ext; simp; tauto
  simp only [softWeight,he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (factor_anti _ _ _) (hw _))
    (draw_nonneg hz _ _)

theorem soft_loss (hw : ∀ σ, 0 ≤ w σ) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P T : Finset α) (m : SoftSample α) :
    softWeight z w P m ≤ 2^T.card * softWeight z w (P ∪ T) m := by
  have he : (P ∪ T) ∪ m.1 = (P ∪ m.1) ∪ T := by ext; simp; tauto
  simp only [softWeight,he]
  rw [mul_left_comm (2^_),mul_left_comm (2^_)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (factor_loss _ _ _) (hw _))
    (draw_nonneg hz _ _)

theorem soft_more_pins (hw : ∀ σ, 0 ≤ w σ) (hp : 0 < ∑ σ, w σ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (P T : Finset α) :
    softProb z w P (AllBlocked P T) ≤
      2^T.card * softProb z w (P ∪ T) (fun m => T ⊆ survivors (P ∪ T) T m) := by
  have h1 := hp.trans_le (soft_total hw hz P)
  have h2 := hp.trans_le (soft_total hw hz (P ∪ T))
  rw [softProb,softProb,mul_div_assoc']
  have hn (Q : Finset α) (p : SoftSample α → Prop) : 0 ≤ softEvent z w Q p := by
    unfold softEvent
    exact sum_nonneg fun m _ => by split; exact soft_nonneg hw hz _ _; exact le_rfl
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hn _ _))
    h2 (soft_anti hw hz P T))
  apply div_le_div_of_nonneg_right _ h1.le
  rw [softEvent,softEvent,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  by_cases he : AllBlocked P T m
  · simp only [ite_eq_left he,ite_eq_left (survivors_full he)]
    exact soft_loss hw hz _ _ _
  · simp only [ite_eq_right he]
    exact mul_nonneg (by positivity) (by split; exact soft_nonneg hw hz _ _; exact le_rfl)

theorem soft_return (h : Stable (symbol w)) (hw : ∀ σ, 0 ≤ w σ) (hp : 0 < ∑ σ, w σ)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (P T : Finset α) :
    softProb z w P (AllBlocked P T) ≤ (2 * softFraction z w (P ∪ T) T) ^ T.card := by
  rw [mul_pow]
  exact (soft_more_pins hw hp hz P T).trans
    (mul_le_mul_of_nonneg_left (soft_negative h hw hp hz subset_union_right) (by positivity))

theorem Valid.soft_return {A : Network.M (Equiv.Perm α)} (h : Valid A)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (P T : Finset α) :
    softProb z (A 1) P (AllBlocked P T) ≤ (2 * softFraction z (A 1) (P ∪ T) T) ^ T.card :=
  HalfPlane.soft_return (h.stable.row 1) (h.nonneg 1)
    (by rw [h.total]; exact zero_lt_one) hz P T

end Dyson.Core.HalfPlane
