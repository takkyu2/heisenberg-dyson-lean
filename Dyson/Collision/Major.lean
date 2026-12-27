module
public import Dyson.Scattering.TwoTag
public import Dyson.Thermal.Walk

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}

theorem green_at (hp : p ≠ 0) :
    12*(green p - step green p) = if -p ∈ dirs then 2/3 else 0 := by
  have hx (v : Site) : tickets green p v = 2*green (p+v) +
      if v = -p then 2*(green p - green 0) else 0 := by
    unfold tickets
    by_cases h : v = -p
    · subst v; simp; ring
    · have hn : p+v ≠ 0 := fun h0 => h (eq_neg_of_add_eq_zero_right h0)
      simp [hn,h]
  have hh := green_free p
  rw [free,delta,ite_eq_right hp] at hh
  rw [step,ite_eq_right hp]
  simp_rw [hx,sum_add_distrib,← Finset.mul_sum,sum_ite_eq',sum_dirs]
  simp only [← sub_eq_add_neg,green_zero]
  unfold six at hh
  split
  next h =>
    have hg : green p = watson-1/3 := by
      simp only [dirs,mem_insert,mem_singleton,neg_eq_iff_eq_neg,neg_neg] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [green_neg,green_axis₂,green_axis₃,green_axis₁]
    linarith only [hh,hg]
  linarith only [hh]

theorem source_le (p : Site) :
    source p ≤ 2 * (if -p ∈ dirs then (2:ℝ)/3 else 0) := by
  by_cases h : p+e₁ = 0
  · rw [add_eq_zero_iff_eq_neg.mp h];norm_num [source,delta,e₁,e₂,e₃,dirs,Prod.ext_iff]
  by_cases h' : p-e₁ = 0
  · rw [sub_eq_zero.mp h'];norm_num [source,delta,e₁,e₂,e₃,dirs,Prod.ext_iff]
  rw [source,delta,delta,ite_eq_right h,ite_eq_right h']
  split <;> norm_num

theorem major (p : Site) (hp : p ≠ 0) : potential p ≤ 2*green p := by
  apply sub_nonpos.mp
  apply maximum (f:=fun q => potential q - 2*green q) _ _ p hp
  · simpa using potential_decay.sub (green_decay.const_mul 2)
  intro q hq
  rw [step_sub,step_scale]
  have h := source_le q
  rw [← green_at hq] at h
  linarith only [h,potential_equation q]

theorem den_nn (k : Wave) : 0 ≤ D k := by
  have := (abs_le.mp (symbol_le k)).2
  unfold symbol at this;unfold D;linarith

theorem den_le (k : Wave) : D k ≤ 6 := by
  have := (abs_le.mp (symbol_le k)).1
  unfold symbol at this;unfold D;linarith

theorem spec_le (ht : 0 ≤ t) (k : Wave) : spectral t k ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (den_nn _))

theorem spec_nn (t : ℝ) (k : Wave) : 0 ≤ spectral t k := (Real.exp_pos _).le
theorem ker_nn (k : Wave) : 0 ≤ kernel k := one_div_nonneg.mpr (den_nn _)

theorem mean_le {f g : Wave → ℝ} (hf : Integrable f cube) (hg : Integrable g cube)
    (h : ∀ᵐ k ∂cube, f k ≤ g k) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (integral_mono_ae hf hg h) (by positivity)

theorem mean_abs {f g : Wave → ℝ} (hf : Integrable f cube) (hg : Integrable g cube)
    (h : ∀ᵐ k ∂cube, |f k| ≤ g k) : |mean f| ≤ mean g := by
  unfold mean;rw [abs_div,abs_of_pos (show 0 < π^3 by positivity)]
  exact div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans (integral_mono_ae hf.abs hg h))
    (by positivity)

end Dyson.Collision
