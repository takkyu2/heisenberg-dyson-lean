module
public import Dyson.Core.Curvature.Central

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


open scoped Matrix.Norms.Operator

def slope₁ (g : ℝ → Mat ι) (x : ℝ) : Mat ι := ((x:ℂ)⁻¹) • (g x - g 0)
def slope₂ (g : ℝ → Mat ι) (x : ℝ) : Mat ι :=
  ((x:ℂ)^2)⁻¹ • (g x + g (-x) - g 0 - g 0)

def bill (P A B H : Mat ι) := size (P * exp A * H * H + P * H * exp B * H)

theorem bill_limit {g : ℝ → Mat ι} (hc : ContinuousAt g 0)
    (hd : Tendsto (slope₁ g) (𝓝[≠] 0) (𝓝 H)) (P : Mat ι) :
    Tendsto (fun x => fee P 1 (g 0) (g x)/x^2) (𝓝[≠] 0) (𝓝 (bill P (g 0) (g 0) H)) := by
  have he : Tendsto (fun x => exp (g x)) (𝓝[≠] 0) (𝓝 (exp (g 0))) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).exp
  have hh := size_limit (((tendsto_const_nhds (x := P*exp (g 0))).mul hd |>.mul hd).add
    ((((tendsto_const_nhds (x := P)).mul hd).mul he).mul hd))
  refine hh.congr fun x => ?_
  simp only [fee,slope₁,mul_one,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← smul_add,
    ← inv_pow,← sq,← Complex.ofReal_pow,← Complex.ofReal_inv,size_smul,div_eq_inv_mul]

theorem rem_plus (P : Mat ι) (g : ℝ → Mat ι) (x : ℝ) :
    (rem P 1 (g 0) (g x) + rem P 1 (g 0) (g (-x))) / x^2 =
      size (P * slope₂ (fun y => exp (g y)) x) - size (P * exp (g 0) * slope₂ g x) := by
  simp only [rem,slope₂,mul_one,Matrix.mul_smul,← Complex.ofReal_pow,← Complex.ofReal_inv,
    size_smul]
  simp only [size,mul_add,mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem bound {g : ℝ → Mat ι} (hh : ∀ x, (g x).IsHermitian)
    (hp : Orth P) (hc : Commute P (g 0)) (h₀ : ContinuousAt g 0)
    (h₁ : Tendsto (slope₁ g) (𝓝[≠] 0) (𝓝 H))
    (h₂ : Tendsto (slope₂ g) (𝓝[≠] 0) (𝓝 B))
    (h₃ : Tendsto (fun x => size (P * slope₂ (fun y => exp (g y)) x)) (𝓝[≠] 0) (𝓝 y)) :
    0 ≤ y - size (P * exp (g 0) * B) ∧
      y - size (P * exp (g 0) * B) ≤ 2 * bill P (g 0) (g 0) H := by
  have he := h₃.sub (size_limit ((tendsto_const_nhds (x := P*exp (g 0))).mul h₂))
  have hf := bill_limit h₀ h₁ P
  have ht (x : ℝ) := remainder (hh 0) (hh x) hp hc
  constructor
  · apply ge_of_tendsto he
    filter_upwards with x
    rw [← rem_plus]
    exact div_nonneg (add_nonneg (ht x).1 (ht (-x)).1) (sq_nonneg _)
  rw [two_mul]
  apply le_of_tendsto_of_tendsto he (hf.add (hf.comp neg_punctured))
  filter_upwards with x
  simp only [← rem_plus,Function.comp_apply,neg_sq,← add_div]
  exact div_le_div_of_nonneg_right (add_le_add (ht x).2 (ht (-x)).2) (sq_nonneg _)

end Dyson.Core.Curvature
