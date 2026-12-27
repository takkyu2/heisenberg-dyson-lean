module
public import Dyson.Core.Arc.Average
public import Dyson.Core.Polar.Equations

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Dyson.Core.Vector
theorem twice (f : α → ℝ) : (2:ℂ) • weightedSpin f sx = R f + N f := by
  have he : pauliX = raise + Angular.lower := by
    ext i j; cases i <;> cases j <;> simp [pauliX,raise,Angular.lower]
  simp only [weightedSpin,sx,R,N,he,map_smul,map_add,Finset.smul_sum,smul_add,smul_smul,
    Finset.sum_add_distrib]
  norm_num [← mul_assoc]
  simp only [show ∀ x : ℝ, (2:ℂ) * x * (1/2) = x from fun x => by ring]
  rfl

theorem trace_X (π : Equiv.Perm α) (z : ℝ) (f : α → ℝ) :
    (trace (W π z * (Wt f * Wt f))).re = 4 * X2 π z f := by
  have hu := (commute_W π z).symm
  have hr := trace_ad hu (R f * R f)
  have hn := trace_ad hu (N f * N f)
  rw [ad_prod,ad_zR,Matrix.mul_add,trace_add] at hr
  rw [ad_prod,ad_zN,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_add,Matrix.mul_neg,trace_add,trace_neg,
    ← neg_add,neg_eq_zero] at hn
  have he : trace (W π z * (Wt f * Wt f)) =
      trace (W π z * (((2:ℂ) • weightedSpin f sx) * ((2:ℂ) • weightedSpin f sx))) := by
    rw [trace_Wt hu,twice,pairT,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp only [Matrix.mul_add,trace_add,add_self_eq_zero.mp hr,add_self_eq_zero.mp hn,
      zero_add,add_zero]
  rw [he,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,
    trace_smul,trace_mul_comm,X2,pow_two]
  simp [smul_eq_mul]; ring

def offset (α : Type) [Fintype α] (h : ℝ) := Real.exp (h*(Fintype.card α/2))

theorem field_tilt (α : Type) [Fintype α] [DecidableEq α] (h : ℝ) :
    field α h = (offset α h:ℂ) • global α (Pin.tilt (Real.exp (-h))) := by
  rw [tilt_many,field,← diagonal_smul]
  congr 1
  funext σ
  simp only [offset,Pi.smul_apply,smul_eq_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    ← Complex.exp_nat_mul,← Complex.exp_add,offset,Complex.ofReal_mul,mag_down]
  push_cast; congr 1; ring

theorem transported (a : Lift α) : transport 0 a = transport 0 (plain a.perm) := by
  ext σ τ; simp only [transport_apply,zero_mul,Complex.exp_zero]; rfl

theorem obs_X (a : Lift α) (h : ℝ) :
    obs (d a) a (rev (field α h)) = offset α h * (4 * X2 a.perm (Real.exp (-h)) (d a)) := by
  rw [obs,rev_trace,rot_mul,rot_transport,rot_mul,rot_Z,← Matrix.mul_assoc,field_tilt,
    transported,Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← trace_X]
  rfl

end Dyson.Core.Arc
