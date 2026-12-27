module
public import Dyson.Core.Curvature.Project

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


def rem (P Q A B : Mat ι) := size (P * exp B * Q - P * exp A * Q - P * exp A * (B-A) * Q)
def fee (P Q A B : Mat ι) :=
  size (P * exp A * (B-A) * Q * (B-A) + P * (B-A) * exp B * Q * (B-A))

theorem fee_block (hp : Orth P) (hq : Orth Q) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hx : P*A = (x:ℂ) • P) (hy : B*Q = (y:ℂ) • Q)
    (hx' : P*exp A = (Real.exp x:ℂ) • P) (hy' : exp B*Q = (Real.exp y:ℂ) • Q) :
    0 ≤ rem P Q A B ∧ rem P Q A B ≤ fee P Q A B := by
  have hd : P*(B-A)*Q = ((y-x:ℝ):ℂ) • (P*Q) := by
    rw [mul_sub,sub_mul,hx,mul_assoc,hy,Complex.ofReal_sub,sub_smul,
      Matrix.smul_mul,Matrix.mul_smul]
  have hd' : size (P*Q*(B-A)) = (y-x)*size (P*Q) := by
    have hx'' := congrArg star hx
    rw [star_mul,hp.symm,ha.isSelfAdjoint.star_eq,star_smul,hp.symm,
      Complex.star_def,Complex.conj_ofReal] at hx''
    rw [size,mul_sub,trace_sub,trace_mul_cycle,trace_mul_cycle P Q A,hx'']
    have hy'' := congrArg star hy
    rw [star_mul,hq.symm,hb.isSelfAdjoint.star_eq,star_smul,hq.symm,
      Complex.star_def,Complex.conj_ofReal] at hy''
    rw [← trace_mul_cycle P Q B,mul_assoc,hy'',Matrix.mul_smul,Matrix.smul_mul,
      Complex.sub_re,← size,← size,size_smul,size_smul,sub_mul]
  have hrem : rem P Q A B = (Real.exp y - Real.exp x - Real.exp x*(y-x))*size (P*Q) := by
    rw [rem,mul_assoc P (exp B),hy',hx',Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.smul_mul,hd,size,trace_sub,trace_sub]
    simp only [trace_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,size]
    ring
  have hfee : fee P Q A B = (Real.exp x+Real.exp y)*(y-x)^2*size (P*Q) := by
    rw [fee,hx',mul_assoc _ (exp B) Q,hy',Matrix.mul_smul]
    simp only [Matrix.smul_mul,hd]
    rw [size,trace_add,Complex.add_re,← size,← size]
    simp only [size_smul,hd']
    ring
  rw [hrem,hfee]
  exact ⟨mul_nonneg (scalar x y).1 (hp.cross hq),
    mul_le_mul_of_nonneg_right (scalar x y).2 (hp.cross hq)⟩

theorem rem_sum (hb : B.IsHermitian) (A P : Mat ι) :
    (∑ y ∈ values hb.eigenvalues, rem P (proj hb y) A B) = rem P 1 A B ∧
    (∑ y ∈ values hb.eigenvalues, fee P (proj hb y) A B) = fee P 1 A B := by
  simp only [rem,fee,size,← Complex.re_sum,← trace_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,proj_sum,and_self]

theorem remainder (ha : A.IsHermitian) (hb : B.IsHermitian) (hp : Orth P) (hc : Commute P A) :
    0 ≤ rem P 1 A B ∧ rem P 1 A B ≤ fee P 1 A B := by
  have he (x : ℝ) :
      0 ≤ rem (P*proj ha x) 1 A B ∧ rem (P*proj ha x) 1 A B ≤ fee (P*proj ha x) 1 A B := by
    rw [← (rem_sum hb A _).1,← (rem_sum hb A _).2]
    have hh (y : ℝ) := fee_block (hp.mul (orth_proj ha x) (proj_commute ha hc _))
      (orth_proj hb y) ha hb (x:=x) (y:=y)
      (by rw [mul_assoc,proj_eigen,Matrix.mul_smul]) (proj_right hb _)
      (by rw [mul_assoc,left_exp,Matrix.mul_smul]) (right_exp hb _)
    exact ⟨sum_nonneg fun y _ => (hh y).1,sum_le_sum fun y _ => (hh y).2⟩
  have hr := And.intro (sum_nonneg (s := values ha.eigenvalues) fun x _ => (he x).1)
    (sum_le_sum (s := values ha.eigenvalues) fun x _ => (he x).2)
  simpa only [rem,fee,size,← Complex.re_sum,← trace_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,proj_sum,mul_one] using hr

end Dyson.Core.Curvature
