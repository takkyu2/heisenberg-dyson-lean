module
public import Dyson.Core.Exposure.Output

/-! The uniform test-return reduction for an arbitrary finite trial. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure.Trial
open Finset Matrix Network HalfPlane
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] (a : Trial α Ω)

def blockProb (P : Finset α) :=
  (∑ r, if P ⊆ captured (a.wire r) ∅ then a.reweighted ∅ r else 0) / a.Z ∅

theorem Z_le (P : Finset α) : a.Z P ≤ a.Z ∅ := by
  unfold Z reweighted
  apply sum_le_sum
  intro r _
  rw [empty_union,union_comm]
  exact mul_le_mul_of_nonneg_left (factor_anti _ _ _) (a.pos _)

theorem reweight_le (P : Finset α) (r : Ω) :
    a.reweighted ∅ r ≤ 2^P.card * a.reweighted P r := by
  unfold reweighted
  rw [empty_union,union_comm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (factor_loss _ _ _) (a.pos _)

theorem blocked_subset (P : Finset α) {r : Ω} (h : P ⊆ captured (a.wire r) ∅) :
    right P ⊆ a.marked P r := by
  have hb : AllBlocked ∅ P (a.wire r) := fun _ hi => (mem_filter.mp (h hi)).2
  have hh := survivors_full hb
  rw [empty_union] at hh
  exact right_mono.mpr hh

theorem test_price (P : Finset α) : a.blockProb P ≤
    2^P.card * (hit (a.reweighted P) (a.marked P) (right P) / a.Z P) := by
  rw [blockProb,mul_div_assoc']
  apply le_trans _ (div_le_div_of_nonneg_left
    (mul_nonneg (by positivity) (hit_nonneg (a.reweighted_nonneg P) _ _)) (a.Z_pos _) (a.Z_le _))
  apply div_le_div_of_nonneg_right _ (a.Z_pos _).le
  rw [hit,Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  by_cases he : P ⊆ captured (a.wire r) ∅
  · rw [ite_eq_left he, ite_eq_left (a.blocked_subset P he)]
    exact a.reweight_le P r
  · rw [ite_eq_right he]
    exact mul_nonneg (by positivity) (by split; exact a.reweighted_nonneg _ _; exact le_rfl)

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
variable (p : Trial (D ⊕ I) Ω)

def firstMass := ∑ r, p.mult r * ∑ i, ∑ j,
  first (arrow (discard (p.wire r) (p.exposed r))) i j

omit [Fintype D] in
theorem ports_card : (ports D I).card = Fintype.card I := by
  rw [ports,card_image_of_injective _ Sum.inr_injective,card_univ]

theorem firstMass_hit :
    (∑ j ∈ ports D I, hit (p.reweighted (ports D I)) (p.marked (ports D I)) {Sum.inr j}) =
      p.firstMass := by
  rw [show ports D I = (univ : Finset I).image Sum.inr from rfl,
    Finset.sum_image Sum.inr_injective.injOn]
  unfold hit
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm (f := fun i j =>
    first (arrow (discard (p.wire r) (p.exposed r))) i j), Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he := survivor_indicator (candidate_captured (p.wire r) (ports D I)) j
  rw [exposed,← he,mul_ite,mul_one,mul_zero]
  simp [marked,right,ports,reweighted,mult]
  congr 1

theorem firstMass_bound :
    p.blockProb (ports D I) ≤
      (2 * (p.firstMass / p.Z (ports D I) / Fintype.card I)) ^ Fintype.card I := by
  have ht := p.simultaneous (ports D I)
  rw [← Finset.sum_div,p.firstMass_hit,ports_card] at ht
  have he := p.test_price (ports D I)
  rw [ports_card] at he
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_left ht (by positivity))

def returnCost (z : ℝ) (U : Finset (D ⊕ I) → Ω → M (D ⊕ I)) :=
  ∑ r, p.mult r * returnMass (z • U (p.exposed r) (p.view (p.exposed r) r))

theorem compare_total {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (U : Finset (D ⊕ I) → Ω → M (D ⊕ I))
    (h : ∀ B r, Candidate (p.wire r) (ports D I) B →
      Submarkov (U B r) ∧ Below (p.holes B r).kernel (z • U B r)) :
    p.firstMass ≤ p.returnCost z U := by
  unfold firstMass returnCost returnMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := (univ : Finset Ω))]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (s := (univ : Finset Ω))]
  refine sum_le_sum fun j _ => ?_
  apply p.compare_first i j (fun B r => passage (z • U B r) i j)
  intro B r hc
  obtain ⟨hu,hb⟩ := h B r hc
  refine ⟨lt_of_le_of_ne (success_nonneg _) (Ne.symm ?_), conditioned_le hz hb hu _ _⟩
  rw [success_det]
  exact isUnit_iff_ne_zero.mp (neumann (Below.powers hz (hb.sub Sum.inl Sum.inl)
    (hu.restrict Sum.inl Sum.inl Sum.inl_injective))).1

theorem firstMass_nonneg : 0 ≤ p.firstMass := by
  rw [← firstMass_hit]
  exact sum_nonneg fun j _ => hit_nonneg (p.reweighted_nonneg _) _ _

theorem reduce {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (U : Finset (D ⊕ I) → Ω → M (D ⊕ I))
    (h : ∀ B r, Candidate (p.wire r) (ports D I) B →
      Submarkov (U B r) ∧ Below (p.holes B r).kernel (z • U B r)) :
    p.blockProb (ports D I) ≤
      (2 * (p.returnCost z U / p.Z (ports D I) / Fintype.card I)) ^ Fintype.card I := by
  apply p.firstMass_bound.trans
  have hn := p.firstMass_nonneg
  have hp := p.Z_pos (ports D I)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (p.compare_total hz U h) hp.le) (by positivity)) (by positivity)) _

end Dyson.Core.Exposure.Trial
