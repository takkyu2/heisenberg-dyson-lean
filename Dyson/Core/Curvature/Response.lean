module
public import Dyson.Core.Curvature.Generator

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


theorem rescale (L : ℕ) [NeZero L] :
    Tendsto (fun x : ℝ => L*x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have ht := ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (L:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
    simpa using ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_ne_zero (by exact_mod_cast NeZero.ne L : (L:ℝ) ≠ 0) hx

theorem real_rescale (s : ℝ) (P : Op (Site L)) (x : ℝ) :
    (L:ℝ)^2 / vacuum (Edge L) s * (diff₂ (seamZ 1 s P) (L*x)).re =
      size (P * slope₂ (fun y => exp (K L s 0 y)) x) := by
  have hv : 0 < vacuum (Edge L) s := Real.exp_pos _
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hz := K_seam P s 0
  rw [mul_zero] at hz
  rw [diff₂,K_seam,← mul_neg,K_seam,hz,slope₂,Matrix.mul_smul,
    ← Complex.ofReal_pow,← Complex.ofReal_inv,size_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,
    sub_zero,Complex.add_re,Complex.sub_re,size,mul_add,mul_sub,trace_add,trace_sub]
  rw [mul_pow,mul_inv]
  field_simp

theorem K_transfer (hs : 0 ≤ s) (P : Op (Site L)) :
    Tendsto (fun x => size (P * slope₂ (fun y => exp (K L s 0 y)) x)) (𝓝[≠] 0)
      (𝓝 (-stress s P * ((L:ℝ)^3 * trExp (torusOp L s 0)))) := by
  have he := ((Complex.continuous_re.tendsto _).comp
    ((central (cont_seam hs P)).comp (rescale L))).const_mul ((L:ℝ)^2 / vacuum (Edge L) s)
  have ht : 0 < trExp (torusOp L s 0) := trExp_pos (torusOp_hermitian _ _ _)
  have hv : 0 < vacuum (Edge L) s := Real.exp_pos _
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hz : -stress s P * ((L:ℝ)^3 * trExp (torusOp L s 0)) =
      (L:ℝ)^2 / vacuum (Edge L) s * (iteratedDeriv 2 (seamZ 1 s P) 0).re := by
    rw [stress,Complex.neg_re,fieldZ_trace L hs]
    field_simp
  rw [hz]
  exact he.congr (real_rescale s P)

def den (L : ℕ) [NeZero L] (s : ℝ) := (L:ℝ)^3 * trExp (torusOp L s 0)
def base (L : ℕ) [NeZero L] (s : ℝ) := exp (torusOp L s 0)

theorem den_pos (L : ℕ) [NeZero L] (s : ℝ) : 0 < den L s :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _) (trExp_pos (torusOp_hermitian _ _ _))

theorem projected (hs : 0 ≤ s) {P : Op (Site L)} (hp : Orth P)
    (hc : Commute P (torusOp L s 0)) :
    0 ≤ -stress s P * den L s - size (P * base L s * K L s 2 0) ∧
      -stress s P * den L s - size (P * base L s * K L s 2 0) ≤
        2 * bill P (torusOp L s 0) (torusOp L s 0) (K L s 1 0) := by
  have hh := bound (K_herm L s 0) hp (by rwa [K_zero]) (K_cont L s).continuousAt
    (K_first L s) (K_second L s) (K_transfer hs P)
  rw [K_zero] at hh
  exact hh

end Dyson.Core.Curvature
