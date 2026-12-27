module
public import Dyson.Core.Sizing.Room
public import Dyson.Core.Sizing.Prices

@[expose] public section
noncomputable section
namespace Dyson.Core.Sizing
open Finset Matrix Filter Topology Real Dyson.Core.Geometry Dilute Bridge Arch Shelter BoxFlux Revelation Sweeps Rough
open scoped Classical

set_option linter.unusedSectionVars false
variable {L d j m n i : ℕ} {p s z t v w c b : ℝ} {f g : ℕ → ℝ} {r q : ℤ}

theorem far : ∀ᶠ L in atTop, exp (-(cap L/32)) ≤ 1/(L:ℝ)^3 := by
  have hf : Grade (fun L => exp (-(cap L/32))) (-400000) := by
    apply (exponential _ (by norm_num : (0:ℝ)<32)).down
    filter_upwards with L
    rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
    have hh : a L ≤ cap L := le_self_pow₀ (a_one L) (by decide)
    linarith
  filter_upwards [(hf.mul (side_grade.pow 3)).below (by decide) zero_lt_one,
      eventually_gt_atTop 0] with L hL he
  exact (le_div_iff₀ (by positivity : (0:ℝ)<L^3)).mpr hL

theorem damping_pos (hc : 0 < c) (hL : 0 < L) : 0 < damping c L := by
  unfold damping;positivity

theorem damping_sq (hc : 0 < c) (L : ℕ) : damping c L ^ 2 = 64*(L:ℝ)^3/c :=
  Real.sq_sqrt (by positivity)

theorem choose (s b : ℝ) (d : ℕ) (hc : 2 ≤ c) : ∀ᶠ L : ℕ in atTop,
    Regime L d (length d L) (count L) s b (fugacity L c) (rate L) (damping c L) (cap L) := by
  filter_upwards [prices s b d,far,gap_bound hc,eventually_gt_atTop 0] with L h hf hg hL
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  have hc' : 0 < c := by linarith
  refine ⟨h₁,h₂,div_pos (a_pos L) (by positivity),damping_pos hc' hL,?_,cap_pos L,
    h₃,hf,h₄,h₅,h₆,h₇,h₈⟩
  rw [damping_sq hc',← mul_div_assoc,le_div_iff₀ hc']
  linarith

def remnant (L : ℕ) :=
  let A := 64000*cap L^5
  288*(L:ℝ)^3*(A/(count L:ℝ)^2)^2 + 12*(A/count L)

def priceC (d : ℕ) := (288*(16*Arch.spread d)^2+12*(16*Arch.spread d))*64

theorem remnant_limit : Tendsto remnant atTop (𝓝 0) := by
  have ha := (cap_grade.pow 5).mult 64000
  have hb := (ha.frac (count_recip.invPow 2)).pow 2
  exact ((((side_grade.pow 3).mult 288).mul hb).add ((ha.frac count_recip).mult 12)).tiny (by decide)

theorem split_fee {A B u v : ℝ} {V : ℕ} (_ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : 0 < u) (hv : 0 < v) :
    36*V*(Flight.forecast A B v u)^2 + 6*Flight.variance A B v u ≤
      (288*V*(A/u^2)^2+12*(A/u))+(288*V*(B/v^2)^2+12*(B/v)) := by
  have h₁ := div_le_div_of_nonneg_left hb hv (le_add_of_nonneg_left hu.le)
  have h₂ := div_le_div_of_nonneg_left hb (pow_pos hv 2)
    (pow_le_pow_left₀ hv.le (le_add_of_nonneg_left hu.le) 2)
  have h₃ := pow_le_pow_left₀ (show 0 ≤ B/(u+v)^2 by positivity) h₂ 2
  have h₄ := sq_nonneg (A/u^2-B/(u+v)^2)
  unfold Flight.forecast Flight.variance
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) V),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) V) h₄]

theorem fee_bound (d : ℕ) (hL : 0 < L) (hc : 0 < c) :
    chargePrice L d (count L) (damping c L) (cap L) ≤ remnant L + priceC d / c := by
  have ha : 0 ≤ 64000*cap L^5 := by have := cap_pos L; positivity
  have hv := damping_pos hc hL
  have hb : 0 ≤ tailScale L d (damping c L) := by unfold tailScale Arch.spread vol; positivity
  apply (split_fee (V:=L^3) ha hb (count_pos L) hv).trans
  rw [Nat.cast_pow]
  apply add_le_add le_rfl
  unfold tailScale priceC
  have he := damping_sq hc L
  field_simp at he ⊢
  linear_combination (288*16*(Arch.spread d)^2+12*Arch.spread d) * he

end Dyson.Core.Sizing
