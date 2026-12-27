module
public import Dyson.Core.Curvature.Sandwich

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


def jet (a : Lift α) (k : ℕ) (x : ℝ) : Op α :=
  Matrix.of fun σ τ => fourierTerm (transport 0 a σ τ) (current a τ) k x

theorem jet_zero (a : Lift α) (x : ℝ) :
    jet a 0 x = transport (Complex.I*x) a := by
  ext σ τ
  simp only [jet,Matrix.of_apply,fourierTerm,transport_apply,pow_zero,mul_one,
    zero_mul,Complex.exp_zero]
  split
  · rw [one_mul]; congr 1; ring
  rw [zero_mul]

theorem jet_one (a : Lift α) :
    jet a 1 0 = Complex.I • velocity a := by
  rw [velocity,current_Z]
  ext σ τ
  simp only [jet,Matrix.of_apply,fourierTerm,Matrix.smul_apply,Matrix.mul_diagonal,
    smul_eq_mul,pow_one,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  ring

theorem jet_two (a : Lift α) :
    jet a 2 0 = -(transport 0 a * diagonal fun σ => (current a σ:ℂ)^2) := by
  ext σ τ
  simp [jet,fourierTerm,Matrix.mul_diagonal,mul_pow,Complex.I_sq]

theorem paint_bond (e : Edge L) (σ : Spin (Site L)) :
    paint (bond e) σ = swapSpin e.1 (tip e) σ := by
  ext i; simp [paint,bond,swapSpin]

theorem current_swap (e : Edge L) (σ : Spin (Site L)) :
    current (bond e) (swapSpin e.1 (tip e) σ) = -current (bond e) σ := by
  simp only [bond_current,swapSpin,Function.comp_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

theorem jet_herm (e : Edge L) (k : ℕ) (x : ℝ) : (jet (bond e) k x).IsHermitian := by
  change star _ = _
  ext σ τ
  have he : τ = swapSpin e.1 (tip e) σ ↔ σ = swapSpin e.1 (tip e) τ := by
    constructor <;> intro hh <;> rw [hh,swapSpin_twice]
  simp only [jet,Matrix.star_apply,Complex.star_def,Matrix.of_apply,fourierTerm,transport_apply,
    paint_bond,he]
  split
  · next hh =>
      rw [hh,current_swap]
      simp [← Complex.exp_conj]
  · simp

theorem jet_cont (a : Lift α) : Continuous (jet a 0) := by
  apply continuous_pi; intro σ; apply continuous_pi; intro τ
  exact continuous_iff_continuousAt.mpr fun x => (fourierTerm_deriv _ _ 0 x).continuousAt

theorem jet_first (a : Lift α) :
    Tendsto (slope₁ (jet a 0)) (𝓝[≠] 0) (𝓝 (jet a 1 0)) := by
  apply tendsto_pi_nhds.mpr; intro σ; apply tendsto_pi_nhds.mpr; intro τ
  simpa only [slope₁,jet,Matrix.smul_apply,Matrix.sub_apply,Matrix.of_apply,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_inv,zero_add] using
    (fourierTerm_deriv (transport 0 a σ τ) (current a τ) 0 0).tendsto_slope_zero

theorem jet_second (a : Lift α) :
    Tendsto (slope₂ (jet a 0)) (𝓝[≠] 0) (𝓝 (jet a 2 0)) := by
  apply tendsto_pi_nhds.mpr; intro σ; apply tendsto_pi_nhds.mpr; intro τ
  let f := fourierTerm (transport 0 a σ τ) (current a τ)
  have hd (k : ℕ) : deriv (f k) = f (k+1) :=
    funext fun x => (fourierTerm_deriv _ _ k x).deriv
  have hc : ContDiff ℝ 2 (f 0) := by
    have hu (k : ℕ) : Differentiable ℝ (f k) := fun x =>
      (fourierTerm_deriv _ _ k x).differentiableAt
    rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,hd]
    refine ⟨hu _,by simp,?_⟩
    rw [show (1:WithTop ℕ∞)=0+1 by simp,contDiff_succ_iff_deriv,hd,contDiff_zero]
    exact ⟨hu _,by simp,(hu _).continuous⟩
  have h := central hc
  rw [iteratedDeriv_succ,iteratedDeriv_one,hd,hd] at h
  unfold diff₂ at h
  simpa only [slope₂,jet,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.of_apply,
    f,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow] using h

end Dyson.Core.Curvature
