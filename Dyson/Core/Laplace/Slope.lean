module
public import Dyson.Core.Laplace.Pick

@[expose] public section
noncomputable section
namespace Dyson.Core.Laplace
open Finset Matrix Complex Filter Topology Metric
open scoped Classical

variable {α : Type} [Fintype α] {p t : α → ℝ}
variable {z : ℂ} {x y M : ℝ}
open scoped ComplexConjugate

variable {F : ℂ → ℂ}

theorem slope_twice (hf : AnalyticAt ℂ F 0) :
    deriv (deriv F) 0 = 2*deriv (dslope F 0) 0 := by
  let G := dslope F 0
  have hg : AnalyticAt ℂ G 0 := hf.dslope 0
  have he : F = fun z => F 0 + z*G z := by
    funext z
    by_cases hz : z = 0
    · simp [hz]
    rw [show G z = _ from dslope_of_ne F hz,slope_def_field,sub_zero,mul_div_cancel₀ _ hz,
      add_sub_cancel]
  have hd : deriv F =ᶠ[𝓝 0] fun z => G z + z * deriv G z := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have hh := (((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).const_add (F 0)).deriv
    rw [one_mul] at hh
    exact (congrArg (fun f => deriv f z) he).trans hh
  rw [hd.deriv_eq]
  have hh := (hg.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' (0:ℂ)).mul hg.deriv.differentiableAt.hasDerivAt)).deriv
  exact hh.trans (by simp [two_mul,G])

def shield (F : ℂ → ℂ) (z : ℂ) := dslope F 0 z * (1-z^2)

theorem shield_deriv (hf : AnalyticAt ℂ F 0) :
    deriv F 0 = shield F 0 ∧ deriv (deriv F) 0 = 2*deriv (shield F) 0 := by
  refine ⟨by simp [shield],?_⟩
  rw [slope_twice hf]
  have hd := ((hf.dslope 0).differentiableAt.hasDerivAt.mul
    (((hasDerivAt_id' (0:ℂ)).pow 2).const_sub 1)).deriv
  unfold shield
  congr 1
  simpa using! hd.symm

theorem shield_pos (h0 : (F 0).im = 0) (hf : 0 ≤ z.im * (F z).im) (hz : ‖z‖ = 1) :
    0 ≤ (shield F z).re := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have he : (1-z^2)/z = conj z - z := by rw [← Complex.inv_eq_conj hz]; field_simp
  rw [shield,dslope_of_ne _ hn,slope_def_field,sub_zero,div_mul_eq_mul_div,mul_div_assoc,he]
  simp only [mul_re,sub_re,sub_im,conj_re,conj_im,h0]; linarith

theorem positive_inside (hf : ∀ z ∈ closedBall (0:ℂ) 1, AnalyticAt ℂ F z)
    (he : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (F z).re) (hz : z ∈ ball (0:ℂ) 1) :
    0 ≤ (F z).re := by
  have hd : DiffContOnCl ℂ (fun z => Complex.exp (-F z)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact fun w hw => (hf w hw).differentiableAt.neg.cexp.differentiableWithinAt
  have ht (w) (hw : w ∈ frontier (ball (0:ℂ) 1)) : ‖Complex.exp (-F w)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,neg_re,neg_nonpos]
    rw [frontier_ball _ one_ne_zero] at hw
    exact he _ (mem_sphere_zero_iff_norm.mp hw)
  have hr := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ht (subset_closure hz)
  rwa [Complex.norm_exp,Real.exp_le_one_iff,neg_re,neg_nonpos] at hr

theorem shield_bound (hf : ∀ z ∈ closedBall (0:ℂ) 1, AnalyticAt ℂ F z)
    (h0 : (F 0).im = 0) (hs : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im * (F z).im) :
    ‖deriv (deriv F) 0‖ ≤ 8 * (deriv F 0).re := by
  have hG (z) (hz : z ∈ closedBall (0:ℂ) 1) : AnalyticAt ℂ (shield F) z :=
    ((hf z hz).dslope 0).mul (analyticAt_const.sub (analyticAt_id.pow _))
  have hp (z) (hz : z ∈ ball (0:ℂ) 1) :=
    positive_inside hG (fun w hw => shield_pos h0 (hs _ hw) hw) hz
  obtain ⟨he,hd⟩ := shield_deriv (hf _ (mem_closedBall_self zero_le_one))
  rw [he,hd,norm_mul,norm_ofNat]
  have hh := hp _ (mem_ball_self zero_lt_one)
  apply le_of_forall_pos_le_add
  intro ε hε
  let K z := shield F 0 - shield F z
  have hK : DifferentiableOn ℂ K (ball 0 1) := fun z hz =>
    ((hG z (ball_subset_closedBall hz)).differentiableAt.const_sub _).differentiableWithinAt
  have hb (z) (hz : z ∈ ball (0:ℂ) 1) : (K z).re ≤ (shield F 0).re + ε/8 := by
    unfold K; rw [sub_re]; linarith [hp z hz]
  have hu := (inner_circle (by positivity) hK (by simp [K]) hb).1
  have ha : deriv K 0 = -deriv (shield F) 0 := by
    exact ((hG 0 (mem_closedBall_self zero_le_one)).differentiableAt.hasDerivAt.const_sub
      (shield F 0)).deriv
  rw [ha,norm_neg] at hu
  linarith

end Dyson.Core.Laplace
