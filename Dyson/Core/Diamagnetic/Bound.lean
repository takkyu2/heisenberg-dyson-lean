module
public import Dyson.Core.Diamagnetic.Pair

@[expose] public section
noncomputable section
namespace Dyson.Core.Diamagnetic
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Curvature
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι E : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {P Q A B H F : Mat ι} {a : Lift α}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J u v : ℝ}

def tilted (x y : E → α) (s h : ℝ) (u : E → ℝ) :=
  (h:ℂ) • Mz α + (s:ℂ) • (∑ e, hop (x e) (y e) (u e))
def penalty (x y : E → α) (s : ℝ) (u : E → ℝ) := (s:ℂ) • ∑ e, bump (x e) (y e) (u e)
def budget (s : ℝ) (u : E → ℝ) := s * ∑ e, (Real.cosh (2*u e)-1)

variable (x y : E → α) (s h : ℝ) (u : E → ℝ)

theorem penalty_herm : (penalty x y s u).IsHermitian :=
  (hermitian_sum _ fun _ => bump_herm _ _ _).smul (adjoint_real _)

theorem sym_part :
    (tilted x y s h u)ᴴ + tilted x y s h u =
      (exponentOp x y s h + penalty x y s u) + (exponentOp x y s h + penalty x y s u) := by
  have he := congrArg (fun f : E → Op α => ∑ e, f e)
    (funext fun e => hop_pair (x e) (y e) (u e))
  simp only [Finset.sum_add_distrib] at he
  have hm : (Mz α)ᴴ = Mz α := (hermitian_real _).eq
  rw [tilted,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,hm,conjTranspose_sum]
  simp only [hop_star,Complex.star_def,Complex.conj_ofReal,exponentOp,penalty]
  have ht := congrArg (fun A : Op α => (s:ℂ) • A) he
  simp only [smul_add] at ht
  rw [add_add_add_comm,add_comm ((s:ℂ) • ∑ e, hop (x e) (y e) (-(u e))),ht]
  abel

theorem tilt_bound (hs : 0 ≤ s) : ‖trace (exp (tilted x y s h u))‖ ≤
    Real.exp (budget s u) * trExp (exponentOp x y s h) := by
  let A := exponentOp x y s h + penalty x y s u
  have ha : A.IsHermitian := (exponentOp_hermitian x y s h).add (penalty_herm _ _ _ _)
  have hb : (tilted x y s h u - A)ᴴ = -(tilted x y s h u - A) := by
    rw [conjTranspose_sub,ha.eq]
    have he : (tilted x y s h u)ᴴ + tilted x y s h u = A + A := sym_part _ _ _ _ _
    rw [eq_sub_iff_add_eq.mpr he]; abel
  have hn := norm_exp ha hb
  rw [add_sub_cancel] at hn
  refine hn.trans (trExp_le ha (exponentOp_hermitian x y s h) ?_)
  intro U i
  rw [value_add,add_comm,penalty,value_smul,value_sum_op,budget]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hs
  refine sum_le_sum fun e _ => ?_
  exact le_trans (Complex.re_le_norm _) ((bump_hull _ _ _).value U i)

end Dyson.Core.Diamagnetic
