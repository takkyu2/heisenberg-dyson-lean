module
public import Dyson.Core.Curvature.Remainder

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


def diff₂ (f : ℝ → ℂ) (x : ℝ) := ((x^2)⁻¹) • (f x + f (-x) - f 0 - f 0)

theorem central {f : ℝ → ℂ} (h : ContDiff ℝ 2 f) :
    Tendsto (diff₂ f) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 f 0)) := by
  have he := (taylor_isLittleO_univ (n := 2) (x₀ := 0) (by simpa using h : ContDiff ℝ (2:ℕ) f)
    ).tendsto_inv_smul_nhds_zero
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  have hs := ((he.add (he.comp hn)).add (tendsto_const_nhds (x := iteratedDeriv 2 f 0)))
  rw [zero_add,zero_add] at hs
  refine (hs.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  dsimp only [Function.comp_apply,diff₂]
  norm_num [taylorWithinEval_succ,iteratedDerivWithin_univ,Complex.real_smul]
  field_simp
  ring

theorem neg_punctured : Tendsto (fun x : ℝ => -x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))).neg
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact neg_ne_zero.mpr hx

theorem cont_seam (hs : 0 ≤ s) (P : Op (Site L)) : ContDiff ℝ 2 (seamZ 1 s P) := by
  rw [seamZ_eq 1 s (by simpa),one_mul]
  have hd := characteristic_deriv s (amplitude P) frequency hs (seam_moments P hs)
  have he (k : ℕ) : deriv (characteristic s (amplitude P) frequency k) =
      characteristic s (amplitude P) frequency (k+1) :=
    funext fun x => (hd k x).deriv
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,he]
  refine ⟨fun x => (hd 0 x).differentiableAt,by simp,?_⟩
  rw [show (1:WithTop ℕ∞)=0+1 by simp,contDiff_succ_iff_deriv,he,contDiff_zero]
  exact ⟨fun x => (hd _ x).differentiableAt,by simp,continuous_iff_continuousAt.mpr (fun x => (hd _ x).continuousAt)⟩

theorem size_limit {g : ℝ → Mat ι} (hg : Tendsto g (𝓝[≠] 0) (𝓝 A)) :
    Tendsto (fun x => size (g x)) (𝓝[≠] 0) (𝓝 (size A)) := by
  have hc : Continuous (size (α := ι)) := by unfold size trace; simp only [diag_apply]; fun_prop
  exact (hc.tendsto A).comp hg

end Dyson.Core.Curvature
