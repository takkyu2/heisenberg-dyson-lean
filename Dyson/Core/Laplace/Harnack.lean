module
public import Dyson.Core.Laplace.Slope

@[expose] public section
noncomputable section
namespace Dyson.Core.Laplace
open Finset Matrix Complex Filter Topology Metric
open scoped Classical

variable {α : Type} [Fintype α] {p t : α → ℝ}
variable {z : ℂ} {x y M : ℝ}
open scoped ComplexConjugate

theorem Weights.third (h : Weights p) (hb : Band p t) (x : ℝ) :
    ‖deriv (deriv (ratio p t)) x‖ ≤ 8 * (deriv (ratio p t) x).re := by
  let F (z : ℂ) := ratio p t (x+z)
  have hd (z) (hz : z ∈ closedBall (0:ℂ) 1) : AnalyticAt ℂ F z := by
    have he : |((x:ℂ)+z).im| < 8 := by
      rw [add_im,ofReal_im,zero_add]
      exact (abs_im_le_norm _).trans_lt ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
    exact (analytic (hb (x+z) he)).comp (f := fun z : ℂ => x+z)
      (analyticAt_const.add analyticAt_id)
  have h0 : (F 0).im = 0 := by simp [F,real_ratio]
  have hs (z : ℂ) (hz : ‖z‖ = 1) : 0 ≤ z.im * (F z).im := by
    have he : |((x:ℂ)+z).im| < 2 := by
      rw [add_im,ofReal_im,zero_add]
      exact (abs_im_le_norm _).trans_lt (by linarith)
    simpa only [add_im,ofReal_im,zero_add] using h.signed hb he
  have ha := shield_bound hd h0 hs
  have hr : deriv F = fun z => deriv (ratio p t) (x+z) :=
    funext (deriv_comp_const_add (ratio p t) x)
  rw [hr,deriv_comp_const_add,add_zero] at ha
  simpa only [add_zero] using ha

def curvature (p t : α → ℝ) (x : ℝ) := (deriv (ratio p t) x).re
def slopeE (p t : α → ℝ) (x : ℝ) := (ratio p t x).re
def pressure (p t : α → ℝ) (x : ℝ) := Real.log (realE p t 0 x)

theorem Weights.on_real (h : Weights p) (t : α → ℝ) (x : ℝ) :
    AnalyticAt ℂ (ratio p t) x := by
  apply analytic; rw [real_eq]; exact ofReal_ne_zero.mpr (h.positive _ _).ne'

theorem Weights.slope (h : Weights p) (t : α → ℝ) (x : ℝ) :
    HasDerivAt (slopeE p t) (curvature p t x) x :=
  (h.on_real t x).differentiableAt.hasDerivAt.real_of_complex

theorem Weights.press (h : Weights p) (t : α → ℝ) (x : ℝ) :
    HasDerivAt (pressure p t) (slopeE p t x) x := by
  have hd : HasDerivAt (realE p t 0) (realE p t 1 x) x := by
    simpa only [real_eq,ofReal_re] using (derivative p t 0 x).real_of_complex
  rw [slopeE,ratio,real_eq,real_eq,← ofReal_div,ofReal_re]
  exact hd.log (h.positive t x).ne'

theorem Weights.harnack (h : Weights p) (hb : Band p t) {x : ℝ} (hx : 0 ≤ x) :
    curvature p t x ≤ curvature p t 0 * Real.exp (8*x) := by
  let f (u : ℝ) := curvature p t u * Real.exp (-(8*u))
  let a (u : ℝ) := (deriv (deriv (ratio p t)) u).re
  have hd (u) : HasDerivAt f ((a u - 8 * curvature p t u) * Real.exp (-(8*u))) u := by
    have hu : HasDerivAt (curvature p t) (a u) u :=
      (h.on_real t u).deriv.differentiableAt.hasDerivAt.real_of_complex
    convert hu.fun_mul (((hasDerivAt_id' u).const_mul 8).neg.exp) using 1
    simp only [Pi.neg_apply]; ring
  have hm : Antitone f := by
    apply antitone_of_deriv_nonpos (fun u => (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (((le_abs_self _).trans (abs_re_le_norm _)).trans (h.third hb u))) (Real.exp_pos _).le
  have he := hm hx
  simpa [f,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] using he

theorem integrate_upper {f g : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (g u) u) (h0 : f 0 = 0)
    (hm : 0 ≤ M) (hg : ∀ u, 0 ≤ u → g u ≤ M*Real.exp (8*u)) (hx : 0 ≤ x) :
    f x ≤ M*Real.exp (8*x) := by
  let F (u : ℝ) := f u - M*Real.exp (8*u)
  have he (u) : HasDerivAt F (g u - M*(Real.exp (8*u)*8)) u := by
    simpa using! (hd u).sub (((hasDerivAt_id' u).const_mul 8).exp.const_mul M)
  have ha : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun u _ => (he u).continuousAt.continuousWithinAt)
      (fun u _ => (he u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(he u).deriv]
    linarith [hg u (interior_subset hu),mul_nonneg hm (Real.exp_pos (8*u)).le]
  have hh := ha (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show x ∈ Set.Ici 0 from hx) hx
  simp only [F,h0,mul_zero,Real.exp_zero,mul_one] at hh
  linarith

theorem Weights.log_bound (h : Weights p) (hb : Band p t)
    (hc : ∑ i, p i*t i = 0) (hx : 0 ≤ x) :
    Real.log (realE p t 0 x) ≤ (∑ i, p i*t i^2)*Real.exp (8*x) := by
  have hh : sumE p t 1 0 = 0 := by simpa [sumE] using congrArg Complex.ofReal hc
  have h2 : sumE p t 2 0 = ((∑ i, p i * t i^2:ℝ):ℂ) := by simp [sumE]
  have h0 : curvature p t 0 = ∑ i, p i*t i^2 := by
    have he : sumE p t 0 0 ≠ 0 := by rw [h.center]; norm_num
    rw [curvature,ofReal_zero,(ratio_deriv he).deriv,h2,ratio,hh,h.center]
    simp only [div_one,sq,zero_mul,sub_zero,ofReal_re]
  have hp : 0 ≤ ∑ i, p i*t i^2 := sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (sq_nonneg _)
  refine integrate_upper (h.press t) (by simp [pressure,realE,h.total]) hp ?_ hx
  intro u hu
  refine integrate_upper (h.slope t) (by simp [slopeE,ratio,hh]) hp (fun y hy => ?_) hu
  rw [← h0]; exact h.harnack hb hy

end Dyson.Core.Laplace
