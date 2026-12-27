module
public import Dyson.Core.Packing.Moments
public import Dyson.Core.Vector.Selection
public import Dyson.Core.Vector.Stress

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


structure Orth (P : Mat ι) : Prop where
  symm : star P = P
  idem : P * P = P

theorem Orth.mul (hp : Orth P) (hq : Orth Q) (hc : Commute P Q) : Orth (P*Q) := by
  constructor
  · rw [star_mul,hp.symm,hq.symm,hc.eq]
  · rw [← mul_assoc,mul_assoc P Q P,← hc.eq,← mul_assoc,hp.idem,mul_assoc,hq.idem]

theorem Orth.compl (hp : Orth P) : Orth (1-P) := by
  constructor
  · rw [star_sub,star_one,hp.symm]
  · rw [sub_mul,mul_sub P,hp.idem,mul_one,sub_self,one_mul,sub_zero]

theorem orth_proj (ha : A.IsHermitian) (r : ℝ) : Orth (proj ha r) :=
  ⟨proj_star ha r,proj_idem ha r⟩

theorem orth_sector (α : Type) [Fintype α] [DecidableEq α] (r q : ℝ) :
    Orth (sector α r q) := ⟨sector_star _ _,sector_idem _ _⟩

theorem size_sq (A : Mat ι) : 0 ≤ size (A * star A) := by
  rw [size,trace,Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [Matrix.star_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem Orth.cross (hp : Orth P) (hq : Orth Q) : 0 ≤ size (P*Q) := by
  have hh := size_sq (P*Q)
  rw [star_mul,hp.symm,hq.symm,← mul_assoc,mul_assoc P Q,hq.idem,size,
    trace_mul_cycle,hp.idem] at hh
  exact hh

theorem size_smul (x : ℝ) (A : Mat ι) : size ((x:ℂ) • A) = x * size A := by
  simp [size,Complex.mul_re]

theorem left_exp (ha : A.IsHermitian) (r : ℝ) :
    proj ha r * exp A = (Real.exp r:ℂ) • proj ha r := by
  simpa using Packing.proj_exp ha 1 r

theorem right_exp (ha : A.IsHermitian) (r : ℝ) :
    exp A * proj ha r = (Real.exp r:ℂ) • proj ha r := by
  rw [((proj_commute ha (Commute.refl _) r).exp_left).eq,left_exp]

theorem proj_right (ha : A.IsHermitian) (r : ℝ) :
    A * proj ha r = (r:ℂ) • proj ha r :=
  (proj_commute ha (Commute.refl _) r).eq.trans (proj_eigen ha r)

theorem scalar (x y : ℝ) :
    0 ≤ Real.exp y - Real.exp x - Real.exp x*(y-x) ∧
    Real.exp y - Real.exp x - Real.exp x*(y-x) ≤
      (Real.exp x+Real.exp y)*(y-x)^2 := by
  have he (x y : ℝ) : 0 ≤ Real.exp y - Real.exp x - Real.exp x*(y-x) := by
    have hw := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,add_sub_cancel] at hw
    linarith
  refine ⟨he x y,?_⟩
  have h₁ := he x y
  have h₂ := he y x
  rcases le_total x y with h|h
  · nlinarith [mul_nonneg h₂ (sub_nonneg.mpr h),mul_nonneg (Real.exp_pos x).le (sq_nonneg (y-x))]
  · nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h),mul_nonneg (Real.exp_pos y).le (sq_nonneg (y-x))]

end Dyson.Core.Curvature
