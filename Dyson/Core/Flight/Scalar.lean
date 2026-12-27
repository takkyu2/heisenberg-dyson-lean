module
public import Dyson.Core.Arc.Budget

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


def par (a b c t : ℝ) := c + 2*t*b + t^2*a

structure Positive (a b c : ℝ) : Prop where
  mass : 0 ≤ a
  cost : 0 ≤ c
  sq : b^2 ≤ a*c

theorem Positive.par_nonneg (h : Positive a b c) (t : ℝ) : 0 ≤ par a b c t := by
  rcases h.mass.eq_or_lt with he|ha
  · have hb : b = 0 := by nlinarith [h.sq,congrArg (· * c) he]
    simpa [par,hb,← he] using h.cost
  apply nonneg_of_mul_nonneg_right _ ha
  unfold par
  nlinarith [h.sq,sq_nonneg (t*a+b)]

theorem Positive.linear (h : Positive a b c) (hu : u ≤ 0)
    (he : ∀ t, par u v w t ≤ 0) : c*u + 2*b*v + a*w ≤ 0 := by
  rcases h.mass.eq_or_lt with ha|ha
  · have hb : b = 0 := by nlinarith [h.sq,congrArg (· * c) ha]
    simpa [← ha,hb] using mul_nonpos_of_nonneg_of_nonpos h.cost hu
  apply le_of_mul_le_mul_left _ ha
  have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (he (b/a))
  rw [mul_zero]
  unfold par at ht
  field_simp at ht
  nlinarith [mul_le_mul_of_nonpos_right h.sq hu]

theorem Positive.chain (h : Positive a b c) (k : Positive u v w) :
    Positive (a*u) (b*u+a*v) (c*u + 2*b*v+a*w) := by
  have h₁ := h.mass
  have h₂ := k.mass
  have hs : 0 ≤ c*u + 2*b*v+a*w := by
    have hp := h.linear (neg_nonpos.mpr h₂) (v := -v) (w := -w) (fun t => by
      simpa only [par,mul_neg,← neg_add,neg_nonpos] using (show -par u v w t ≤ 0 from
        neg_nonpos.mpr (k.par_nonneg t)))
    linarith
  refine ⟨mul_nonneg h₁ h₂,hs,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h.sq (sq_nonneg u),
    mul_le_mul_of_nonneg_left k.sq (sq_nonneg a)]

theorem positive_of_par (h : 0 ≤ a) (k : ∀ t, 0 ≤ par a b c t) : Positive a b c := by
  have hc : 0 ≤ c := by simpa [par] using k 0
  refine ⟨h,hc,?_⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [ha,hb]
    have ht := k (-(c+1)/b)
    unfold par at ht
    rw [ha,mul_zero,add_zero, mul_assoc,div_mul_cancel₀ _ hb] at ht
    linarith
  have ht := k (-b/a)
  unfold par at ht
  field_simp at ht
  linarith

theorem positive_sum {ι : Type} [Fintype ι] {A B C : ι → ℝ}
    (h : ∀ i, Positive (A i) (B i) (C i)) :
    Positive (∑ i, A i) (∑ i, B i) (∑ i, C i) := by
  refine positive_of_par (sum_nonneg fun i _ => (h i).mass) (fun t => ?_)
  simpa only [par,sum_add_distrib,← Finset.mul_sum] using
    sum_nonneg (s := univ) fun i _ => (h i).par_nonneg t

end Dyson.Core.Flight
