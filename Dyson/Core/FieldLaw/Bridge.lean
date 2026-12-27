module
public import Dyson.Core.FieldLaw.Tilt

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

open Real
variable [NeZero k]

def fee (L : ℕ) (h d : ℝ) := exp (2*d*h*(L:ℝ)^3)

theorem loop_split (ht : 0 ≤ t) (hh : t ≤ h) (a : Lift α) (x : ℝ) :
    loopField t a ≤ exp (t*x) + exp ((t-h)*x)*loopField h a := by
  apply le_of_mul_le_mul_left _ (count_pos a)
  rw [mul_add,mul_left_comm (count a) _ (loopField h a),← colour_mgf,← colour_mgf]
  have he : count a * exp (t*x) = ∑ _ : Cycle a → Bool, exp (t*x) := by
    simp [count]
  rw [he,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rcases le_total (mag (colour a b)) x with hx|hx
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)) (by positivity)
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hh)]

theorem regular {a : Lift (Site L)} (hh : 0 ≤ h) (hr : 0 < r)
    (hb : Real.log 2 / r ≤ h*d/2) (ha : 2*m s-d ≤ longMass r a)
    (hu : phiL L s h ≤ h*(m s+d)) :
    ratio L s h ≤ fee L h d * loopField h a := by
  unfold fee
  apply le_trans _ (mul_le_mul_of_nonneg_left (loopField_long h hr a) (exp_pos _).le)
  rw [ratio,← exp_add,exp_le_exp,volume,Nat.cast_pow]
  have hv := volume_pos L
  rw [longMass,volume,Nat.cast_pow,le_div_iff₀ hv] at ha
  linarith only [mul_le_mul_of_nonneg_right hu hv.le,
    mul_le_mul_of_nonneg_right hb hv.le, mul_le_mul_of_nonneg_left ha hh]

theorem good (hs : 0 ≤ s) (hh : 0 ≤ h) (hr : 0 < r)
    (hb : Real.log 2 / r ≤ h*d/2) (hu : phiL L s h ≤ h*(m s+d))
    (u : Room L k) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    chance s 0 u * x ≤ chance s 0 u * missing s d r u + fee L h d * (chance s h u*x) := by
  have h0 := (weights hs 0).nonneg u
  unfold missing
  split
  next he =>
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hx' h0)
      (mul_nonneg (exp_pos _).le (mul_nonneg ((weights hs h).nonneg u) hx))
  next he =>
    rw [mul_zero,zero_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hx
    rw [chances hs h,← mul_div_assoc,le_div_iff₀ (ratio_pos _ _ _)]
    have ha := regular hh hr hb (le_of_not_gt he) hu
    exact (mul_le_mul_of_nonneg_left ha h0).trans_eq (by ring)

theorem C6 (hs : 0 ≤ s) (hh : 0 ≤ h) (hr : 0 < r)
    (hb : Real.log 2 / r ≤ h*d/2) (hu : phiL L s h ≤ h*(m s+d))
    {F : Room L k → ℝ} (hf : ∀ u, F u ∈ Set.Icc (0:ℝ) 1) :
    clock s 0 F ≤ Mass.massLower L s d r + fee L h d * clock s h F := by
  rw [← missing_mass (k:=k) hs,clock_sum,clock_sum s 0 (missing _ _ _),clock_sum s h,
    Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun u _ => good hs hh hr hb hu u (hf u).1 (hf u).2

end Dyson.Core.FieldLaw
