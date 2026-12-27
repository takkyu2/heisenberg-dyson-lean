module
public import Dyson.Core.Laplace.Lines

@[expose] public section
noncomputable section
namespace Dyson.Core.Laplace
open Finset Matrix Complex Filter Topology Metric
open scoped Classical

variable {α : Type} [Fintype α] {p t : α → ℝ}
variable {z : ℂ} {x y M : ℝ}
open scoped ComplexConjugate

theorem field_sign {a b : ℂ} (h : 2*inner ℝ b (a*I) ≤ 0) :
    0 ≤ (a/b).im := by
  rw [Complex.div_im,← sub_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  change 2 * ((a*I)*conj b).re ≤ 0 at h
  simp only [mul_re,mul_im,I_re,I_im,conj_re,conj_im] at h
  linarith

theorem Weights.pick (h : Weights p) (hb : Band p t) (hz : z.im ∈ Set.Ioo 0 2) :
    0 ≤ (ratio p t z).im := by
  let F (w : ℂ) := sumE p t 0 (z.re + w*I)
  have he : HasDerivAt F (sumE p t 1 z * I) (z.im:ℂ) := by
    simpa only [Function.comp_def,Complex.re_add_im,one_mul] using!
      (derivative p t 0 ((z.re:ℂ)+z.im*I)).comp (z.im:ℂ)
        (((hasDerivAt_id' (z.im:ℂ)).mul_const I).const_add (z.re:ℂ))
  have hf : AntitoneOn (fun y : ℝ => ‖F y‖^2) (Set.Icc 0 2) :=
    fun i hi j hj hij => pow_le_pow_left₀ (norm_nonneg _) (h.falling hb _ hi hj hij) 2
  have hr := hf.derivWithin_nonpos (x := z.im)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2),he.comp_ofReal.norm_sq.deriv,
    show F z.im = sumE p t 0 z by unfold F; rw [Complex.re_add_im]] at hr
  exact field_sign hr

theorem Weights.signed (h : Weights p) (hb : Band p t) (hz : |z.im| < 2) :
    0 ≤ z.im * (ratio p t z).im := by
  rcases lt_trichotomy 0 z.im with hp|hp|hp
  · exact mul_nonneg hp.le (h.pick hb ⟨hp,(abs_lt.mp hz).2⟩)
  · rw [← hp,zero_mul]
  have he := h.pick hb (z := conj z) (by
    rw [conj_im]; exact ⟨neg_pos.mpr hp,by linarith [(abs_lt.mp hz).1]⟩)
  rw [ratio,reflect,reflect,← map_div₀,conj_im] at he
  exact mul_nonneg_of_nonpos_of_nonpos hp.le (neg_nonneg.mp he)

theorem real_ratio (p t : α → ℝ) (x : ℝ) : (ratio p t x).im = 0 := by
  rw [ratio,real_eq,real_eq,← ofReal_div,ofReal_im]

end Dyson.Core.Laplace
