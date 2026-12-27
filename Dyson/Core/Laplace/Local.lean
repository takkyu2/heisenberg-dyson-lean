module
public import Dyson.Core.Laplace.Moments

@[expose] public section
noncomputable section
namespace Dyson.Core.Laplace
open Finset Matrix Complex Filter Topology Metric
open scoped Classical

variable {α : Type} [Fintype α] {p t : α → ℝ}
variable {z : ℂ} {x y M : ℝ}
open scoped ComplexConjugate

variable {R C : ℝ} {F : ℂ → ℂ}

theorem Weights.log_on (h : Weights p) (hR : 0 < R)
    (he : ∀ z ∈ ball (0:ℂ) R, sumE p t 0 z ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ (∀ z ∈ ball (0:ℂ) R, HasDerivAt F (ratio p t z) z) ∧
      ∀ z ∈ ball (0:ℂ) R, Complex.exp (F z) = sumE p t 0 z := by
  have hd : DifferentiableOn ℂ (ratio p t) (ball 0 R) :=
    fun z hz => (analytic (he z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨F,hF,hg⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨F,hF,hg,?_⟩
  let H z := Complex.exp (F z) / sumE p t 0 z
  have ha (z) (hz : z ∈ ball 0 R) : HasDerivAt H 0 z := by
    have hb := he z hz
    convert (hg z hz).cexp.div (derivative p t 0 z) hb using 1
    simp only [ratio,Nat.zero_add]
    field_simp; ring
  intro z hz
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) R).isPreconnected
    (fun w hw => (ha w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (ha w hw).deriv) hz (mem_ball_self hR)
  have h0 : H 0 = 1 := by simp [H,hF,h.center]
  exact (div_eq_one_iff_eq (he z hz)).mp (hc.trans h0)

theorem inner_bound (hM : 0 < M) (hR : 0 < R)
    (hf : DifferentiableOn ℂ F (ball 0 R)) (h0 : F 0 = 0)
    (he : ∀ z ∈ ball (0:ℂ) R, (F z).re ≤ M)
    (hz : ‖z‖ ≤ R/2) : ‖F z‖ ≤ 2*M := by
  have hx : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  apply (Complex.borelCaratheodory_zero hM hf (fun z h => he z h) hR hx h0).trans
  rw [div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem inner_circle (hM : 0 < M) (hf : DifferentiableOn ℂ F (ball 0 1)) (h0 : F 0 = 0)
    (he : ∀ z ∈ ball (0:ℂ) 1, (F z).re ≤ M) :
    ‖deriv F 0‖ ≤ 4*M ∧ ‖deriv (deriv F) 0‖ ≤ 16*M := by
  have hd : DiffContOnCl ℂ F (ball 0 (1/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0)]
    exact hf.mono (closedBall_subset_ball (by norm_num))
  have hb (z) (hz : z ∈ sphere (0:ℂ) (1/2)) : ‖F z‖ ≤ 2*M :=
    inner_bound hM (by norm_num) hf h0 he (mem_sphere_zero_iff_norm.mp hz).le
  constructor
  · exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd hb).trans_eq (by ring)
  have hu := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num) hd hb
  norm_num [iteratedDeriv_succ,Nat.factorial] at hu
  linarith

theorem Weights.variance (h : Weights p) (hM : 0 < M) (ht : ∀ i, |t i| ≤ M)
    (hc : ∑ i, p i*t i = 0)
    (he : ∀ z ∈ ball (0:ℂ) 1, sumE p t 0 z ≠ 0) :
    ∑ i, p i * t i ^ 2 ≤ 16*M := by
  obtain ⟨F,hF,hd,hg⟩ := h.log_on zero_lt_one he
  have hb (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : (F z).re ≤ M := by
    rw [← Real.exp_le_exp,← Complex.norm_exp,hg z hz]
    exact (h.grow ht z).trans (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left hM.le (mem_ball_zero_iff.mp hz).le))
  have hh := (inner_circle hM
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hF hb).2
  have hr : deriv F =ᶠ[𝓝 0] ratio p t := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact (hd z hz).deriv
  have h1 : sumE p t 1 0 = 0 := by simpa [sumE] using congrArg Complex.ofReal hc
  have h2 : sumE p t 2 0 = ((∑ i, p i * t i^2:ℝ):ℂ) := by simp [sumE]
  rw [hr.deriv_eq,(ratio_deriv (he 0 (mem_ball_self zero_lt_one))).deriv,
    ratio,h.center,h1,h2] at hh
  simp only [div_one,sq,zero_mul,sub_zero,
    Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans (by simpa only [sq] using hh)

theorem Weights.lower (h : Weights p) (hb : Band p t)
    (hM : 0 < M) (ht : ∀ i, |t i| ≤ M) (hz : |z.im| ≤ 2) :
    realE p t 0 z.re ≤ Real.exp (8*M) * ‖sumE p t 0 z‖ := by
  let d := Laplace.tilt p t z.re
  have hu := h.tilt t z.re
  have ha (w : ℂ) (hw : w ∈ ball (0:ℂ) 4) : sumE d t 0 w ≠ 0 := by
    rw [tilt_eq]
    apply div_ne_zero _ (ofReal_ne_zero.mpr (h.positive _ _).ne')
    apply hb
    rw [add_im,ofReal_im,zero_add]
    exact (abs_im_le_norm _).trans_lt ((mem_ball_zero_iff.mp hw).trans (by norm_num))
  obtain ⟨F,hF,hd,hg⟩ := hu.log_on (by norm_num) ha
  have hm (w : ℂ) (hw : w ∈ ball (0:ℂ) 4) : (F w).re ≤ 4*M := by
    rw [← Real.exp_le_exp,← Complex.norm_exp,hg w hw]
    exact (hu.grow ht w).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le hM.le))
  let u := (z.im:ℂ)*I
  have hn : ‖u‖ ≤ 4/2 := by norm_num [u]; exact hz
  have hh := inner_bound (by positivity) (by norm_num)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) hF hm hn
  have h1 : 1 ≤ Real.exp (8*M)*‖Complex.exp (F u)‖ := by
    rw [Complex.norm_exp,← Real.exp_add,Real.one_le_exp_iff]
    linarith [(abs_le.mp ((abs_re_le_norm (F u)).trans hh)).1]
  have h2 : (z.re:ℂ)+u = z := Complex.re_add_im z
  rw [hg u (mem_ball_zero_iff.mpr (by linarith)),tilt_eq,h2,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (h.positive t z.re).le,← mul_div_assoc,le_div_iff₀ (h.positive _ _),
    one_mul] at h1
  exact h1

end Dyson.Core.Laplace
