module
public import Dyson.Crossing.Split

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

def diff (x y : α) (σ : Spin α) := Ledger.one (σ x ≠ σ y)
def flipped (x y : α) : Equiv.Perm (Spin α) :=
  ⟨swapSpin x y,swapSpin x y,swapSpin_twice _ _,swapSpin_twice _ _⟩

theorem diff_flip (x y : α) (σ : Spin α) :
    diff x y (flipped x y σ) = diff x y σ := by simp [diff,flipped,swapSpin,ne_comm]

theorem off_entry (x y : α) (σ τ : Spin α) :
    off x y σ τ = if σ = flipped x y τ then (diff x y τ:ℂ) else 0 := by
  simp only [off,charges,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,pair,Matrix.of_apply,smul_eq_mul]
  change _ = if σ = swapSpin x y τ then _ else _
  split
  next h =>
    subst σ
    simp only [swapSpin,Function.comp_apply,Equiv.swap_apply_left]
    cases hx : τ x <;> cases hy : τ y <;> norm_num [diff,Ledger.one,hx,hy,Core.charge]
  simp

theorem pair_real (a b : ℂ) :
    (a * (star b)).re ≤ (Complex.normSq a + Complex.normSq b)/2 := by
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  nlinarith only [sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]

theorem contact (x y : α) (U : BasisChange (Spin α)) (i : Spin α) :
    value U (off x y) i ≤ value U (rd (diff x y)) i := by
  let p := flipped x y
  let f (j : Spin α) := Complex.normSq (U.val i j)*diff x y j
  have he : (∑ j, (f (p j)+f j)/2) = ∑ j, f j := by
    rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp];ring
  rw [value_rd,← show _ = ∑ j, Complex.normSq (U.val i j)*diff x y j from he,
    Quantum.value,change,Matrix.mul_apply,Complex.re_sum]
  apply sum_le_sum;intro j _
  rw [Matrix.mul_apply,Matrix.star_eq_conjTranspose,conjTranspose_apply]
  simp only [off_entry,mul_ite,mul_zero,Fintype.sum_ite_eq']
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply (mul_le_mul_of_nonneg_right (pair_real ..) (show 0 ≤ diff x y j from one_nn _)).trans_eq
  simp only [f,p,diff_flip];ring

end Dyson.Contact
