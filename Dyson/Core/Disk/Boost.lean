module
public import Dyson.Core.Disk.Sector

@[expose] public section
noncomputable section
namespace Dyson.Core.Disk
open Finset Matrix HalfPlane Complex Function
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {w : Equiv.Perm α → ℝ} {x y : α → ℂ} {u v a b c : ℂ} {M : α → Two}

variable {A B : Two}
def Boost (A : Two) := Aᴴ * pauliZ * A = pauliZ

theorem boost_one : Boost 1 := by simp [Boost]

theorem form (f : Bool → ℂ) :
    (star f ⬝ᵥ (pauliZ *ᵥ f)).re = ‖f true‖^2 - ‖f false‖^2 := by
  simp [dotProduct,pauliZ,Matrix.mulVec_diagonal,charge,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

theorem Boost.strict (ha : Boost A) (hb : Strict B) : Strict (A*B) := by
  intro t ht
  let f := send B t
  have he : star (A *ᵥ f) ⬝ᵥ (pauliZ *ᵥ (A *ᵥ f)) = star f ⬝ᵥ (pauliZ *ᵥ f) := by
    rw [star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      show Aᴴ*pauliZ*A = _ from ha]
  have hh : ‖f false‖ < ‖f true‖ := hb t ht
  have hg := congrArg Complex.re he
  rw [form,form] at hg
  change ‖((A*B) *ᵥ vec t) false‖ < ‖((A*B) *ᵥ vec t) true‖
  rw [← Matrix.mulVec_mulVec]
  change ‖(A *ᵥ f) false‖ < ‖(A *ᵥ f) true‖
  nlinarith only [hg,hh,norm_nonneg (f false),norm_nonneg ((A *ᵥ f) true),
    norm_nonneg ((A *ᵥ f) false)]

theorem zz : pauliZ * pauliZ = 1 := by
  ext i j; cases i <;> cases j <;> norm_num [pauliZ,charge,Matrix.mul_apply]

theorem boost_exp (ha : pauliZ * Aᴴ * pauliZ = -A) : Boost (NormedSpace.exp A) := by
  let U : Twoˣ := ⟨pauliZ,pauliZ,zz,zz⟩
  have he : NormedSpace.exp (-A) =
      pauliZ * NormedSpace.exp (Aᴴ) * pauliZ := by
    rw [← ha]; exact Matrix.exp_units_conj U _
  rw [Matrix.exp_conjTranspose] at he
  have hh := Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left
  rw [neg_add_cancel,NormedSpace.exp_zero,he] at hh
  rw [Boost,← one_mul ((NormedSpace.exp A)ᴴ),← zz,
    mul_assoc pauliZ, mul_assoc pauliZ (pauliZ * _),mul_assoc pauliZ (_ * _),← hh]
  simp

theorem strict_field (hv : 0 < v.re) : Strict (singleField v) := by
  intro t ht
  simp only [send,singleField,Matrix.mulVec_diagonal,vec,charge]
  norm_num
  rw [Complex.norm_exp,Complex.norm_exp]
  simp only [Complex.div_ofNat_re,Complex.neg_re,neg_div]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le ht).trans_lt
    (Real.exp_lt_exp.mpr (by linarith))

end Dyson.Core.Disk
