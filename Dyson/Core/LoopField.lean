module
public import Dyson.Core.Convex

/-! Positive cycle weights at a real field. The normalization is taken
with respect to the *zero-field interacting* clock measure. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

variable {α : Type} [Fintype α]

def factor (h : ℝ) (j : ℕ) := (Real.exp (h*j/2) + Real.exp (-(h*j/2))) / 2

def loopField (h : ℝ) (a : Lift α) := ∏ c, factor h (length a c)

theorem factor_ge (h : ℝ) (j : ℕ) : 1 ≤ factor h j := by
  unfold factor
  linarith [Real.add_one_le_exp (h*j/2), Real.add_one_le_exp (-(h*j/2))]

theorem loopField_ge (h : ℝ) (a : Lift α) : 1 ≤ loopField h a :=
  Finset.one_le_prod₀ (fun _ _ => factor_ge _ _)

theorem colour_mgf (h : ℝ) (a : Lift α) :
    (∑ b : Cycle a → Bool, Real.exp (h * mag (colour a b))) = count a * loopField h a := by
  have hex (b : Cycle a → Bool) :
      h * mag (colour a b) = ∑ c, charge (b c) * (h * length a c / 2) := by
    rw [colour_mag, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _; ring
  simp_rw [hex, Real.exp_sum]
  rw [← Fintype.prod_sum (fun c (b : Bool) => Real.exp (charge b * (h*length a c/2)))]
  unfold count loopField
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  simp only [Fintype.sum_bool, charge, ↓reduceIte, Bool.false_eq_true, one_mul,
    neg_mul, factor]
  ring

variable {L : ℕ} [NeZero L] {s : ℝ}

theorem closed_field (h : ℝ) (a : Lift (Site L)) :
    (∑ σ : Spin (Site L), longitudinal (Site L) h σ (paint a σ)) = count a * loopField h a := by
  rw [← colour_mgf, ← colour_sum a (fun σ => Real.exp (h * mag σ))]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : paint a σ = σ
  · simp [longitudinal, he]
  · simp [longitudinal, he, Ne.symm he]

theorem fieldZ_loop (hs : 0 ≤ s) (h : ℝ) :
    HasSum (fun ω : History (Edge L) => mass bond s ω * loopField h (run bond ω))
      (fieldZ L s h) := by
  convert seamSum_hasSum hs (longitudinal (Site L) h) 0 using 1 <;> try rfl
  funext ω
  simp only [seamMoment, pow_zero, mul_one, closed_field, mass, mul_assoc]

theorem fieldZ_ratio (hs : 0 ≤ s) (h : ℝ) :
    fieldZ L s h / fieldZ L s 0 = Real.exp (phiL L s h * (L:ℝ)^3) := by
  rw [phiL_field L hs, div_mul_cancel₀ _ (volume_pos L).ne',
    Real.exp_log (div_pos (fieldZ_positive hs h) (fieldZ_positive hs 0))]

theorem loopField_sum (hs : 0 ≤ s) (h : ℝ) :
    HasSum (fun ω : History (Edge L) => law bond s ω * loopField h (run bond ω))
      (Real.exp (phiL L s h * (L:ℝ)^3)) := by
  rw [← fieldZ_ratio hs, fieldZ_zero hs]
  simpa only [law, div_mul_eq_mul_div] using
    (fieldZ_loop (L := L) hs h).div_const (normalizer (bond (L := L)) s)

theorem spin_field_sum (hs : 0 ≤ s) (h : ℝ) :
    HasSum (fun σ : Spin (Site L) => spinLaw s 0 σ * Real.exp (h * mag σ))
      (Real.exp (phiL L s h * (L:ℝ)^3)) := by
  have hmg := phiL_mgf (L := L) hs 0 h
  simp only [phiL_zero, sub_zero] at hmg
  rw [← hmg]
  exact hasSum_fintype _

end Dyson.Core
