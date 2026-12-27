module
public import Dyson.Core.Vector.Casimir
public import Dyson.Core.Radius
public import Dyson.Core.Symmetric.Invariant

@[expose] public section
noncomputable section
namespace Dyson.Core.Vector
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Pin
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P A B H F : Op α} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J : ℝ}


theorem gap (hg : 1 < |radius r - radius t|) :
    (r-t)^3 - (2*(r-t)^2 + 4*((r-t)*t)) ≠ 0 := by
  have hr : r ≠ t := by intro he; norm_num [he] at hg
  intro he
  have hw : (r-t)^2 - 2*(r+t) = 0 :=
    (mul_eq_zero.mp (show (r-t)*((r-t)^2 - 2*(r+t)) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hr)
  have h₁ : 1+4*r = (r-t+1)^2 := by linarith
  have h₂ : 1+4*t = (r-t-1)^2 := by linarith
  rw [radius,radius,h₁,h₂,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,← sub_div,
    sub_sub_sub_cancel_right,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
  have he' := abs_abs_sub_abs_le (r-t+1) (r-t-1)
  rw [show r-t+1-(r-t-1)=2 by ring,abs_of_pos (by norm_num : (0:ℝ)<2)] at he'
  linarith

theorem restrict_ad (hr : P * Angular.C α = (r:ℂ) • P) (ht : Angular.C α * B = (t:ℂ) • B)
    (X : Op α) : P * ad (Angular.C α) X * B = ((r-t:ℝ):ℂ) • (P*X*B) := by
  rw [ad,mul_sub,sub_mul,← mul_assoc P (Angular.C α),hr,Matrix.smul_mul,Matrix.smul_mul,
    ← mul_assoc P X,mul_assoc (P*X),ht,Matrix.mul_smul,Complex.ofReal_sub,sub_smul]

theorem selection (hr : P * Angular.C α = (r:ℂ) • P) (ht : Angular.C α * B = (t:ℂ) • B)
    (hg : 1 < |radius r - radius t|) (f : α → ℝ) : P * Z f * B = 0 := by
  have he := congrArg (fun X => P*X*B) (ad_CZ₃ (f := f))
  simp only [two_mul,show (4:Op α)=2+2 by norm_num,add_mul,two_mul,mul_add] at he
  rw [restrict_ad hr ht,restrict_ad hr ht,restrict_ad hr ht] at he
  have he' : P * (ad (Angular.C α) (Z f) * Angular.C α) * B =
      (t:ℂ) • (((r-t:ℝ):ℂ) • (P*Z f*B)) := by
    rw [← mul_assoc,mul_assoc _ (Angular.C α) B,ht,Matrix.mul_smul,restrict_ad hr ht]
  rw [he'] at he
  have hz : (((r-t)^3 - (2*(r-t)^2 + 4*((r-t)*t)):ℝ):ℂ) • (P*Z f*B) = 0 := by
    push_cast
    rw [sub_smul,sub_eq_zero]
    convert he using 1 <;> module
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast gap hg)

theorem left_eigen (r : ℝ) :
    sphere α r * Angular.C α = (r:ℂ) • sphere α r := proj_eigen C_hermitian r
theorem right_eigen (r : ℝ) :
    Angular.C α * sphere α r = (r:ℂ) • sphere α r :=
  ((proj_commute C_hermitian (Commute.refl _) r).eq).trans (left_eigen r)

def velocity (a : Lift α) : Op α := transport 0 a * Z (fun i => (a.disp i:ℝ))

theorem velocity_selection (hg : 1 < |radius r - radius t|) (a : Lift α) :
    sphere α r * velocity a * sphere α t = 0 := by
  have hi : invariant (transport 0 a) := fun T => (copies_transport a T).symm
  rw [velocity,← mul_assoc,← (hi.sphere r).eq,mul_assoc,mul_assoc,← mul_assoc (sphere α r),
    selection (left_eigen _) (right_eigen _) hg,mul_zero]

end Dyson.Core.Vector
