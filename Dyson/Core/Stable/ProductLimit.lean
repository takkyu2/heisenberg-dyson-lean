module
public import Mathlib

/-! A noncommutative exponential product formula. The inverse function
theorem is used only at the identity. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Filter Topology NormedSpace

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem infinitesimal_product [NormedAlgebra ℚ A] {f : ℝ → A} {a : A} (h0 : f 0 = 1) (h : HasDerivAt f a 0) :
    Tendsto (fun n : ℕ => f (n:ℝ)⁻¹ ^ n) atTop (𝓝 (exp a)) := by
  let e := ContinuousLinearEquiv.refl ℝ A
  have de : HasStrictFDerivAt exp (e : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  let g := de.localInverse exp e 0
  have he : f 0 = exp (0:A) := by simp [h0]
  have dg : HasFDerivAt g (1 : A →L[ℝ] A) (f 0) := by
    rw [he]
    exact de.to_localInverse.hasFDerivAt
  have hg : g (f 0) = 0 := by
    rw [he]
    exact de.localInverse_apply_image
  have hr : ∀ᶠ x in 𝓝 (f 0), exp (g x) = x := by
    rw [he]
    exact de.eventually_right_inverse
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))
  have ds : HasDerivAt (g ∘ f) a 0 := dg.comp_hasDerivAt 0 h
  have hb : Tendsto (fun n : ℕ => n • g (f (n:ℝ)⁻¹)) atTop (𝓝 a) := by
    simpa only [Function.comp_def,zero_add,hg,sub_zero,inv_inv,Nat.cast_smul_eq_nsmul] using
      ds.tendsto_slope_zero.comp ht
  refine ((exp_continuous.tendsto a).comp hb).congr' ?_
  filter_upwards [(h.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).eventually hr]
    with n hn
  simp only [Function.comp_apply] at hn ⊢
  rw [exp_nsmul,hn]

def orderedStep {E : Type} (X : E → A) (s t : ℝ) : List E → A
  | [] => 1
  | i::l => (1+(s*t) • (X i-1)) * orderedStep X s t l

omit [CompleteSpace A] in
theorem step_zero {E : Type} (X : E → A) (s : ℝ) (l : List E) :
    orderedStep X s 0 l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [orderedStep,ih]

omit [CompleteSpace A] in
theorem step_deriv {E : Type} (X : E → A) (s : ℝ) (l : List E) :
    HasDerivAt (fun t => orderedStep X s t l) (s • (l.map (fun i => X i-1)).sum) 0 := by
  induction l with
  | nil => simpa [orderedStep] using hasDerivAt_const (0:ℝ) (1:A)
  | cons i l ih =>
    have he := ((((hasDerivAt_id' (0:ℝ)).const_mul s).smul_const (X i-1)).const_add (1:A)).mul ih
    simpa only [Pi.mul_def, orderedStep, List.map_cons, List.sum_cons,smul_add,step_zero,
      mul_zero, zero_smul,add_zero,mul_one,one_mul] using he

theorem ordered_limit [NormedAlgebra ℚ A] {E : Type} [Fintype E] (X : E → A) (s : ℝ) :
    Tendsto (fun n : ℕ => orderedStep X s (n:ℝ)⁻¹ Finset.univ.toList ^ n) atTop
      (𝓝 (exp (s • ∑ i, (X i-1)))) := by
  apply infinitesimal_product (f := fun t => orderedStep X s t Finset.univ.toList) (step_zero X s _)
  simpa using step_deriv X s Finset.univ.toList

end Dyson.Core.HalfPlane
