module
public import Dyson.Core.Boundary.Volume
public import Dyson.Core.Mass.Tail
public import Dyson.Core.Polar.Fixed

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

open Real Polar

theorem exp_large {d : ℝ} (hd : 0 < d) (A : ℝ) :
    ∀ᶠ c : ℝ in atTop, A*c ≤ Real.exp (d*c) := by
  filter_upwards [eventually_ge_atTop (4*A/d^2),eventually_ge_atTop 0] with c hc hc'
  have h1 := (div_le_iff₀ (by positivity : 0 < d^2)).mp hc
  have h2 := pow_le_pow_left₀ (a:=d*c/2) (by positivity)
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at h2
  linarith [mul_le_mul_of_nonneg_right h1 hc']

theorem shape_lower (hm : 0 < m s) (hd : 0 < d) :
    ∀ᶠ c : ℝ in atTop, 8*c*Real.exp (c*(m s-d)) ≤ shape c (m s) 0 := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (1/m s),
    exp_large hd (32*m s)] with c hc hm' hh
  have h : 1 ≤ c*m s := (div_le_iff₀ hm).mp hm'
  have h1 := mul_le_mul_of_nonneg_right hh (Real.exp_pos (c*(m s-d))).le
  rw [← Real.exp_add,show d*c+c*(m s-d) = c*m s by ring] at h1
  have h2 : Real.exp (c*(-m s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 := add_one_le_exp (c*m s)
  rw [shape,add_zero,add_zero,le_div_iff₀ (by positivity)]
  linarith

theorem scale_small (hm : 0 < m s) (hc : 0 < c) (hL : c ≤ (L:ℝ)^3) :
    scale L s c ≤ 4*c / shape c (m s) 0 := by
  have hv := volume_pos L
  have hz : |c/(L:ℝ)^3| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_one hv];exact hL
  have he := Real.abs_exp_sub_one_le hz
  rw [abs_of_pos (div_pos hc hv)] at he
  refine div_le_div_of_nonneg_right ?_ (shape_pos hm hc).le
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) hv.le
  apply hh.trans
  rw [mul_left_comm,mul_div_cancel₀ _ hv.ne'];linarith

theorem launch (hs : 0 ≤ s) (hm : 0 < m s) (ht : Layers.Sharp s) (hd : 0 < d) :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ n in atTop,
      c*(m s-d) ≤ phiL (side n) s (c/(side n:ℝ)^3) * (side n:ℝ)^3 := by
  filter_upwards [shape_lower hm hd,eventually_gt_atTop 0] with c hh hc
  have hv := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp side_limit
  filter_upwards [(tilt_J hs ht hm hc).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hv.eventually (eventually_ge_atTop c)] with n he hL
  rw [tilt_joint _ hs,fieldZ_ratio hs] at he
  have ha := scale_small (L:=side n) hm hc hL
  have hb := mul_le_mul_of_nonneg_right ha (Real.exp_pos (phiL (side n) s (c/(side n:ℝ)^3) * (side n:ℝ)^3)).le
  have h1 := (lt_div_iff₀ (shape_pos hm hc)).mp
    (show 1/2 < 4*c * Real.exp (phiL (side n) s (c/(side n:ℝ)^3) * (side n:ℝ)^3) /
       shape c (m s) 0 by rw [mul_div_right_comm];exact he.trans_le hb)
  apply Real.exp_le_exp.mp
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem slopes (hs : 0 ≤ s) (ht : 0 < t) (hh : t ≤ h) (he : t*a ≤ phiL L s t) :
    h*a ≤ phiL L s h ∧ a ≤ mL L s h := by
  have hm := (le_div_iff₀' ht).mpr he |>.trans (mL_secants hs ht).1
  have ha := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hh)
  exact ⟨by linarith [supporting (L:=L) hs t h],hm.trans (mL_mono L hs hh)⟩

theorem below (hs : 0 ≤ s) (hm : 0 < m s) (ht : Layers.Sharp s) (hd : 0 < d) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ h : ℝ, 0 ≤ h →
      h*(m s-d)*(side n:ℝ)^3 - c ≤ phiL (side n) s h*(side n:ℝ)^3 := by
  obtain ⟨c,hc,hb⟩ := ((eventually_gt_atTop 0).and (launch hs hm ht hd)).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with n hn
  intro h hh
  have hv := volume_pos (side n)
  by_cases he : c/(side n:ℝ)^3 ≤ h
  · have ha := (slopes (L:=side n) (a:=m s-d) hs (div_pos hc hv) he (by
      rw [div_mul_eq_mul_div,div_le_iff₀ hv]
      exact hn)).1
    exact (sub_le_self _ hc.le).trans (mul_le_mul_of_nonneg_right ha hv.le)
  have ha := (lt_div_iff₀ hv).mp (lt_of_not_ge he)
  have hl := mul_le_mul_of_nonneg_left (show m s-d ≤ 1 by linarith [(m_range hs).2])
    (mul_nonneg hh hv.le)
  linarith [mul_nonneg (phiL_range (L:=side n) hs h).1 hv.le]

theorem above (hs : 0 ≤ s) (hd : 0 < d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Set.Ioc (0:ℝ) 1 ∧
      ∀ᶠ n in atTop, phiL (side n) s h ≤ h*(m s+d) := by
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds, (m_slope hs).eventually (gt_mem_nhds (show m s < m s+d by linarith))]
    with h hh hl he
  exact ⟨⟨hh,hl⟩,(phi_limit s h).eventually_le_const ((div_lt_iff₀' hh).mp he)⟩

end Dyson.Core.FieldLaw
