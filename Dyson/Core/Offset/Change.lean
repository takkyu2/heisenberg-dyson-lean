module
public import Dyson.Core.Offset.Blend

@[expose] public section
noncomputable section
namespace Dyson.Core.Offset
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Flight Real Sweeps Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ]
variable {L n : ℕ} [NeZero L] {B C D : Finset α} {a b : Lift α} {z p y : ℝ}
variable {U W : Curve α} {A E : Aug α} {x : α → ZMod L} {F G : α → ℝ}

variable {K X Y P H : M α}

def alter (F : α → ℝ) (y : ℝ) (K : M α) : M α :=
  Matrix.of fun i j => K i j * exp (y*(F j-F i))

theorem alter_mul (F : α → ℝ) (y : ℝ) (K P : M α) :
    alter F y (K*P) = alter F y K * alter F y P := by
  ext i j
  simp only [alter,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  rw [show y*(F j-F i)=y*(F k-F i)+y*(F j-F k) by ring,exp_add]
  ring

theorem alter_det (F : α → ℝ) (y : ℝ) (K : M α) :
    (1-alter F y K).det = (1-K).det := by
  let a := diagonal fun i => exp (y*F i)
  let b := diagonal fun i => exp (-y*F i)
  have he : a*b = 1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [a,b,← exp_add,← add_mul]
    simp [a,b,h]
  have hd : alter F y K = b * (K*a) := by
    ext i j
    simp only [a,b,diagonal_mul,mul_diagonal,alter,Matrix.of_apply]
    rw [show y*(F j-F i) = y*F j+ -y*F i by ring,exp_add]
    ring
  rw [hd,det_one_sub_mul_comm,Matrix.mul_assoc,he,mul_one]

theorem alter_blend (F : α → ℝ) (y p : ℝ) (P H : M α) :
    alter F y (blend p P H) = blend p (alter F y P) (alter F y H) := by
  ext i j
  simp only [alter,Matrix.of_apply,Network.blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem scale (h : Flight.Regular U K X Y) (p : ℝ) :
    Flight.Regular (fun y => p • U y) (p • K) (p • X) (p • Y) := by
  have hh {U : Curve α} {X : M α} {y : ℝ} (hx : Speed U X y) :
      Speed (fun r => p • U r) (p • X) y :=
    fun i j => (hx i j).const_mul p
  have he := regular_of (h.2.2.1.mono fun _ hx => hh hx) (hh h.2.2.2)
  rwa [h.1,h.2.1] at he

def changeK (B : Finset α) (z : ℝ) (F : α → ℝ) (U : Curve α) (y : ℝ) :=
  alter F y (z • (blind B * U y))

theorem change_blend (B : Finset α) (z p : ℝ) (F : α → ℝ) (U W : Curve α) (y : ℝ) :
    changeK B z F (fun y => blend p (U y) (W y)) y =
      blend p (changeK B z F U y) (changeK B z F W y) := by
  rw [changeK,changeK,changeK,← alter_blend]
  simp only [Network.blend,Matrix.mul_add,Matrix.mul_smul,smul_add,smul_comm z (1-p),smul_comm z p]

def shifted (F : α → ℝ) (a : Lift α) (i : α) := d a i+F (a.perm i)-F i
def jet (P : M α) (F : α → ℝ) (k : ℕ) : M α :=
  Matrix.of fun i j => P i j * (F i)^k

theorem change_atom (B : Finset α) (z : ℝ) (F : α → ℝ) (a : Lift α) (y : ℝ) (i j : α) :
    changeK B z F (fun y => Network.wire y a) y i j =
      (z • kernel (raw a B)) i j * exp (y*shifted F a i) := by
  simp only [changeK,alter,Matrix.of_apply,blind_left,Matrix.smul_apply,smul_eq_mul,
    raw_row,Network.wire,shifted,d]
  split_ifs <;> first | ring1 | (rw [show y*((a.disp i:ℝ)+F (a.perm i)-F i) =
    y*a.disp i + y*(F (a.perm i)-F i) by ring,exp_add]; subst j; ring)

end Dyson.Core.Offset
