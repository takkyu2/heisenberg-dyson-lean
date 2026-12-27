module
public import Dyson.Core.Curvature.Scale
public import Dyson.Core.FreeEnergy.Complex

@[expose] public section
noncomputable section
namespace Dyson.Core.Diamagnetic
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Curvature
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι E : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {P Q A B H F : Mat ι} {a : Lift α}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J u v : ℝ}

def flux (x y : α) (σ : Spin α) := charge (σ x) - charge (σ y)
def hop (x y : α) (u : ℝ) : Op α :=
  Matrix.of fun σ τ => if σ = swapSpin x y τ then (Real.exp (u*flux x y τ):ℂ) else 0

def off (x y : α) : Op α := ((2:ℂ)⁻¹) • (pair x y - charges x * pair x y * charges x)
def bump (x y : α) (u : ℝ) := ((Real.cosh (2*u)-1:ℝ):ℂ) • off x y

theorem off_hull (x y : α) : Hull (off x y) 1 := by
  have ha : Hull (pair x y) 1 := .unit (pair_unitary _ _)
  exact ((ha.sub (((charged x).mul ha).mul (charged x))).scale (2:ℂ)⁻¹).mono (by norm_num)

theorem bump_hull (x y : α) (u : ℝ) : Hull (bump x y u) (Real.cosh (2*u)-1) :=
  ((off_hull x y).scale _).mono (by rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)),mul_one])

theorem bump_herm (x y : α) (u : ℝ) : (bump x y u).IsHermitian := by
  apply IsHermitian.smul _ (adjoint_real _)
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  apply (pair_hermitian _ _).sub
  have h : (charges x)ᴴ = charges x := (hermitian_real _).eq
  rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,h,(pair_hermitian _ _).eq,mul_assoc]

theorem flux_swap (x y : α) (σ : Spin α) : flux x y (swapSpin x y σ) = -flux x y σ := by
  simp [flux,swapSpin]

theorem hop_star (x y : α) (u : ℝ) : (hop x y u)ᴴ = hop x y (-u) := by
  ext σ τ
  have he : τ = swapSpin x y σ ↔ σ = swapSpin x y τ := by
    constructor <;> intro hh <;> rw [hh,swapSpin_twice]
  simp only [hop,Matrix.conjTranspose_apply,Matrix.of_apply,he]
  split
  · next hh => rw [hh,flux_swap,mul_neg,neg_mul,Complex.star_def,Complex.conj_ofReal]
  simp

theorem hop_pair (x y : α) (u : ℝ) :
    hop x y u + hop x y (-u) = (pair x y + bump x y u) + (pair x y + bump x y u) := by
  ext σ τ
  simp only [Matrix.add_apply,hop,bump,off,charges,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,pair,Matrix.of_apply,
    smul_eq_mul]
  split
  · next he =>
    rw [he]
    simp only [flux,swapSpin,Function.comp_apply,Equiv.swap_apply_left]
    cases τ x <;> cases τ y <;> norm_num [charge,Real.cosh_eq] <;>
      ring_nf
  simp

end Dyson.Core.Diamagnetic
