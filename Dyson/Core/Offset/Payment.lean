module
public import Dyson.Core.Offset.Barycenter

@[expose] public section
noncomputable section
namespace Dyson.Core.Offset
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Flight Real Sweeps Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ]
variable {L n : ℕ} [NeZero L] {B C D : Finset α} {a b : Lift α} {z p y : ℝ}
variable {U W : Curve α} {A E : Aug α} {x : α → ZMod L} {F G : α → ℝ}

open Turns

theorem cash_out {X Y : M α} {f : α → ℝ}
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hx : Submarkov (kernel A))
    (ha : Sound A) (h : Cash A z (z • potential z A) X Y f) :
    ∃ g, Expense (z • kernel A) X Y g ∧ (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ gain z A := by
  have hp := sub_nonneg.mpr hz.2.le
  let F := z • potential z A
  let g := fun i => f i + (1-z)*(F i)^2
  have hg (i) : 0 ≤ g i := add_nonneg (h.1 i) (mul_nonneg hp (sq_nonneg _))
  refine ⟨g,?_,hg,?_⟩
  · intro i t
    apply (h.2.2 i t).trans
    rw [← bellman hz hx,mulVec_smul,Pi.sub_apply]
    simp only [g,F,Pi.smul_apply,smul_eq_mul]
    linarith [mul_nonneg hp (sq_nonneg (t-z*potential z A i))]
  have he : z * Arc.cost A 1 F F + 2*(1-z)*norm2 F = z * gain z A := by
    rw [Arc.cost,← bellman hz hx,gain]
    simp only [F,norm2,dotProduct_sub,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have hb : (∑ i, g i) ≤ z * gain z A := by
    rw [← he]
    simp only [g,sum_add_distrib,← Finset.mul_sum]
    have ht : ∑ i, F i ^ 2 = norm2 F := by simp [norm2,dotProduct,pow_two]
    rw [ht]
    exact add_le_add h.2.1 (by linarith [mul_nonneg hp (norm2_pos F)])
  exact hb.trans (mul_le_of_le_one_left (le_trans (mul_nonneg hp (norm2_pos _))
    (ha.bound hz hx)) hz.2.le)

theorem Mix.payment (h : Mix x B C U A) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hx : Submarkov (kernel A)) (ha : Sound A) (G : α → ℝ) (y : ℝ) :
    let F := z • potential z A
    ∃ X Y f, Flight.Regular (changeK B z F U) (z • kernel A) X Y ∧
      Bound (⟨x,F,G,y⟩ : Frame α L) (z • kernel A) X Y
        (changeK B z G U y) (changeK B z G U (-y)) ∧
      Expense (z • kernel A) X Y f ∧ (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ gain z A := by
  intro F
  obtain ⟨X,Y,g,hr,hb,hc⟩ := h.pay hz.1 F G y
  obtain ⟨f,he,hf,hg⟩ := cash_out hz hx ha hc
  exact ⟨X,Y,f,hr,hb,he,hf,hg⟩

end Dyson.Core.Offset
