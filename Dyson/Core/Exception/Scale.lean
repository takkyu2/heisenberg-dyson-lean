module
public import Dyson.Core.Exception.Change

@[expose] public section
noncomputable section
namespace Dyson.Core.Exception
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Revelation Dilute
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {a : Lift α} {B D : Finset α} {i j : α} {z w p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]
open Dyson.Core.Pointed Refresh FieldLaw
variable {M : Model} {u j : ℕ} {hs : Bracket s u} {φ : Filter Model}

theorem shortfall (hs : Bracket s u) (hc : Cold u) :
    1-2*m s ≤ smallRate u := by
  apply (hs.magnetization hc).trans
  rw [fineRate,smallRate,mul_one_div]
  have hp := dyad_pos u
  have he : Dilute.amplitude ≤ dyad u ^ 6 := by
    have ha := pow_le_pow_right₀ (dyad_ge u) (by decide : 5 ≤ 6)
    linarith [hc.enough,amplitude_pos]
  field_simp
  exact he

theorem rate_ratio (hs : 0 ≤ s) (h : ℝ) :
    pinZ L s h ∅ / fieldZ L s 0 = exp ((-h/2 + phiL L s h)*(L:ℝ)^3) := by
  rw [pinZ_field hs,mul_div_assoc,fieldZ_ratio hs,← Real.exp_add]
  congr 1;ring

theorem rate_bound (hs : Bracket s u) (hc : Cold u) (H : Ordered s) :
    ∃ c : ℝ, ∀ᶠ j in atTop, ∀ h > 0, exp (-(h/2)*(4*smallRate u*(side j:ℝ)^3)) *
      pinZ (side j) s (h/2) ∅ / pinZ (side j) s h ∅ ≤
        exp (c - smallRate u * (h * (side j:ℝ)^3)) := by
  obtain ⟨c,_,ht⟩ := below H.warm.le H.ferro H.sharp (half_pos (smallRate_pos u))
  refine ⟨c,?_⟩
  filter_upwards [ht] with j hj
  intro h hh
  have hf := (phiL_range (L:=side j) H.warm.le (h/2)).2
  rw [abs_of_pos (half_pos hh)] at hf
  rw [mul_div_assoc]
  conv_lhs => rhs;rw [← div_div_div_cancel_right₀ (fieldZ_positive (L:=side j) H.warm.le 0).ne']
  rw [rate_ratio H.warm.le,rate_ratio H.warm.le,← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
  have hv := volume_pos (side j)
  linarith [mul_le_mul_of_nonneg_right hf hv.le,hj h hh.le,
    mul_le_mul_of_nonneg_right (shortfall hs hc) (mul_pos hh hv).le]

end Dyson.Core.Exception
