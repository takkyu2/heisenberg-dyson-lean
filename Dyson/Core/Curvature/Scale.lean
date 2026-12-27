module
public import Dyson.Core.Curvature.Hull

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


def charges (x : α) : Op α := diagonal fun σ => (charge (σ x):ℂ)

theorem charged (x : α) : Hull (charges x) 1 := by
  apply Hull.unit
  have he : star (charges x) = charges x := (hermitian_real _).isSelfAdjoint
  rw [mem_unitaryGroup_iff,he,charges,diagonal_mul_diagonal]
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp [charge]
    split <;> norm_num
  simp [h]

theorem bond_Z (e : Edge L) :
    Hull (Z (fun i => ((bond e).disp i:ℝ))) 2 := by
  have he : Z (fun i => ((bond e).disp i:ℝ)) =
      (axis e:ℂ) • (charges e.1 - charges (tip e)) := by
    rw [current_Z,charges,charges,diagonal_sub,← diagonal_smul]
    congr 1; funext σ
    simp only [Pi.smul_apply,smul_eq_mul,bond_current,Complex.ofReal_mul,
      Complex.ofReal_intCast,Complex.ofReal_sub,mul_comm]
  rw [he]
  exact (((charged _).sub (charged _)).scale (axis e:ℂ)).mono (by
    unfold axis; split <;> norm_num)

theorem bond_T (e : Edge L) : Hull (transport 0 (bond e)) 1 := by
  rw [← pair_bond]; exact .unit (pair_unitary _ _)

theorem bond_first (e : Edge L) : Hull (jet (bond e) 1 0) 2 := by
  rw [jet_one,velocity]
  simpa only [Complex.norm_I,one_mul] using ((bond_T e).mul (bond_Z e)).scale Complex.I

theorem bond_second (e : Edge L) : Hull (jet (bond e) 2 0) 4 := by
  have hh := ((bond_T e).mul ((bond_Z e).mul (bond_Z e))).scale (-1)
  rw [jet_two]
  simpa only [current_Z,diagonal_mul_diagonal,pow_two,neg_one_smul,norm_neg,norm_one,one_mul,
    show (2:ℝ)*2 = 4 by norm_num] using hh

theorem bound_K₁ (L : ℕ) [NeZero L] (hs : 0 ≤ s) :
    Hull (K L s 1 0) (6*s*(L:ℝ)^3) := by
  refine ((Hull.sum univ (bond_first (L:=L))).scale (s:ℂ)).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,card_univ,edge_count]
  push_cast; exact le_of_eq (by ring)

theorem bound_K₂ (L : ℕ) [NeZero L] (hs : 0 ≤ s) :
    Hull (K L s 2 0) (12*s*(L:ℝ)^3) := by
  refine ((Hull.sum univ (bond_second (L:=L))).scale (s:ℂ)).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,card_univ,edge_count]
  push_cast; exact le_of_eq (by ring)

def p (s : ℝ) (P : Op (Site L)) := size (P * base L s) / trExp (torusOp L s 0)

theorem stress_upper (hs : 0 ≤ s) {P : Op (Site L)} (hp : Orth P)
    (hc : Commute P (torusOp L s 0)) : stress s P ≤ 12*s*p s P := by
  rw [← mul_le_mul_iff_left₀ (den_pos L s)]
  have ht : 0 < trExp (torusOp L s 0) := trExp_pos (torusOp_hermitian _ _ _)
  have he := (abs_le.mp ((bound_K₂ L hs).estimate (torusOp_hermitian _ _ _) hp hc)).1
  have hb := (projected hs hp hc).1
  have hi : 12*s*p s P * den L s = 12*s*(L:ℝ)^3 * size (P*base L s) := by
    rw [p,den]; field_simp
  rw [hi]
  unfold base at *
  linarith

end Dyson.Core.Curvature
