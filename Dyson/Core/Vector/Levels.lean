module
public import Dyson.Core.Vector.Rotation
public import Dyson.Core.Multiplet

@[expose] public section
noncomputable section
namespace Dyson.Core.Vector
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Pin
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P A B H F : Op α} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J : ℝ}


theorem shift_down (r q : ℝ) : D α * sector α r q = sector α r (q-1) * D α := by
  have he := congrArg star (sector_shift (α := α) r (q-1))
  simpa only [star_mul,sector_star,U_star,sub_add_cancel] using he.symm

def w (r q : ℝ) := r-q*(q+1)
def sample (A : Op α) (r q : ℝ) := (trace (sector α r q * A)).re

theorem ad_eq (A : Op α) (r q : ℝ) :
    sample (ad (D α) (ad (U α) A)) r q =
      w r q * (sample A r q - sample A r (q+1)) +
      w r (q-1) * (sample A r q - sample A r (q-1)) := by
  have h₁ : trace (sector α r q * (D α * (A * U α))) =
      (w r q:ℂ) * trace (sector α r (q+1) * A) := by
    rw [← mul_assoc,← mul_assoc,trace_mul_cycle,← mul_assoc,sector_shift,
      mul_assoc (sector α r (q+1)),sector_ud,add_sub_cancel_right,mul_comm (q+1),
      Matrix.smul_mul,trace_smul]; rfl
  have h₂ : trace (sector α r q * (U α * A * D α)) =
      (w r (q-1):ℂ) * trace (sector α r (q-1) * A) := by
    rw [← mul_assoc,← mul_assoc,trace_mul_cycle,← mul_assoc,shift_down,
      mul_assoc (sector α r (q-1)),sector_du,Matrix.smul_mul,trace_smul]; rfl
  simp only [sample,ad,mul_sub,sub_mul,trace_sub]
  rw [h₁,h₂,← mul_assoc (D α),sector_du_aux,← mul_assoc _ (A * U α),
    mul_assoc _ (A * U α),mul_assoc A,← mul_assoc,trace_mul_cycle,sector_ud_aux]
  simp only [w,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sub_add_cancel]
  ring
where
  sector_du_aux (A : Op α) : sector α r q * (D α * U α * A) =
      (w r q:ℂ) • sector α r q * A := by rw [← mul_assoc,sector_du]; rfl
  sector_ud_aux (A : Op α) : U α * D α * sector α r q * A =
      (w r (q-1):ℂ) • sector α r q * A := by
    have he := congrArg star (sector_ud (α := α) r q)
    simp only [star_mul,sector_star,U_star,D_star,star_smul,Complex.star_def,Complex.conj_ofReal] at he
    rw [he,w,sub_add_cancel,mul_comm (q-1)]

def obs (f : α → ℝ) (a : Lift α) (P : Op α) :=
  (trace (P * (transport 0 a * (Z f*Z f)))).re

theorem obs_y (a : Lift α) (f : α → ℝ) (r q : ℝ) :
    obs f a (rev (sector α r q)) = sample (transport 0 a * pairT f) r q := by
  rw [obs,rev_trace,rot_mul,rot_transport,rot_mul,rot_Z,← mul_assoc,
    trace_Wt ((sector_comm_Z (α := α) r q).mul_left (Mz_commute 0 a).symm),mul_assoc]
  rfl

theorem obs_shift (a : Lift α) (f : α → ℝ) (r q : ℝ) (hw : w r q ≠ 0) :
    let k := fun q => obs f a (sector α r q) + 2 * obs f a (rev (sector α r q))
    k q = k (q+1) := by
  have he := ladder_trace ((copies_transport a raise).mul_right (full_comm f)) r q
  have h := congrArg Complex.re (he.resolve_left (fun e => hw (sub_eq_zero.mpr e)))
  simp only [full,mul_add,trace_add,Complex.add_re] at h
  dsimp only
  rw [obs_y,obs_y,obs,obs,sample,sample,two_mul,two_mul]
  exact h

theorem obs_eq (a : Lift α) (f : α → ℝ) (r q : ℝ) :
    let k := fun q => obs f a (sector α r q)
    w r q * (k q - k (q+1)) + w r (q-1) * (k q - k (q-1)) =
      4 * (k q - obs f a (rev (sector α r q))) := by
  dsimp only
  rw [obs_y]
  change w r q * (sample _ r q - sample _ r (q+1)) +
    w r (q-1) * (sample _ r q - sample _ r (q-1)) = _
  rw [← ad_eq,ad_prod,ad_zero (show Commute (U α) (transport 0 a) from copies_transport a raise),zero_mul,zero_add,
    ad_prod,ad_zero (show Commute (D α) (transport 0 a) from copies_transport a Angular.lower),zero_mul,zero_add,double_ad]
  simp only [sample,obs,mul_add,mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

end Dyson.Core.Vector
