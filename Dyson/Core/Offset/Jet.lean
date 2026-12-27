module
public import Dyson.Core.Offset.Change

@[expose] public section
noncomputable section
namespace Dyson.Core.Offset
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Flight Real Sweeps Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ]
variable {L n : ℕ} [NeZero L] {B C D : Finset α} {a b : Lift α} {z p y : ℝ}
variable {U W : Curve α} {A E : Aug α} {x : α → ZMod L} {F G : α → ℝ}

open Turns

theorem jet_regular (B : Finset α) (z : ℝ) (F : α → ℝ) (a : Lift α) :
    let K := z • kernel (raw a B)
    Flight.Regular (changeK B z F (fun y => Network.wire y a)) K
      (jet K (shifted F a) 1) (jet K (shifted F a) 2) := by
  intro K
  let U := changeK B z F (fun y => Network.wire y a)
  let V := fun y => jet (U y) (shifted F a) 1
  have hu : U 0 = K := by ext; simp [U,K,change_atom]
  have he (y : ℝ) : Speed U (V y) y := by
    intro i j
    simp only [V,jet,Matrix.of_apply,U,change_atom,pow_one]
    have hx := (((hasDerivAt_id' y).mul_const (shifted F a i)).exp).const_mul (K i j)
    simpa only [one_mul,← mul_assoc] using hx
  have hv : Speed V (jet K (shifted F a) 2) 0 := by
    intro i j
    have hh := (he 0 i j).mul_const (shifted F a i)
    simp only [V,jet,Matrix.of_apply,hu,pow_one] at hh
    simpa only [V,jet,Matrix.of_apply,pow_one,pow_two,mul_assoc] using hh
  have hh := regular_of (Eventually.of_forall he) hv
  rw [show V 0 = jet K (shifted F a) 1 by unfold V; rw [hu],hu] at hh
  exact hh

theorem jet_bound (B : Finset α) (hz : 0 ≤ z) (F G : α → ℝ) (y : ℝ) (ha : Compatible x a) :
    let K := z • kernel (raw a B)
    let U := fun y => Network.wire y a
    Bound (⟨x,F,G,y⟩ : Frame α L) K (jet K (shifted F a) 1) (jet K (shifted F a) 2)
      (changeK B z G U y) (changeK B z G U (-y)) := by
  intro K U i j
  simp only [jet,Matrix.of_apply,pow_one,U,change_atom,K,Matrix.smul_apply,smul_eq_mul,
    raw_row,neg_mul]
  by_cases hj : a.perm i = j
  · subst j
    simpa only [↓reduceIte,shifted,d] using
      link.atom (s:=⟨x,F,G,y⟩) (ha i) (mul_nonneg hz
        (show 0 ≤ (if i ∈ B then (0:ℝ) else 1) by split <;> norm_num))
  simp [hj,link.zero]

def Cash (A : Aug α) (z : ℝ) (F : α → ℝ) (X Y : M α) (f : α → ℝ) :=
  (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ z * Arc.cost A 1 F F ∧
    ∀ i t, (∑ j, par ((z • kernel A) i j) (X i j) (Y i j) t) ≤
      z*t^2 + 2*t*z*(drift A i + (kernel A *ᵥ F) i - F i) + f i

def single (a : Lift α) (B : Finset α) (z : ℝ) (F : α → ℝ) (i : α) :=
  z * (if i ∈ B then (F i)^2 else (shifted F a i)^2)

theorem jet_cash (a : Lift α) (B : Finset α) (hz : 0 ≤ z) (F : α → ℝ) :
    let K := z • kernel (raw a B)
    Cash (raw a B) z F (jet K (shifted F a) 1) (jet K (shifted F a) 2) (single a B z F) := by
  intro K
  refine ⟨fun i => mul_nonneg hz (by split <;> positivity),?_,?_⟩
  · rw [Arc.cost,norm2,raw_work,raw_pair,raw_drift]
    conv_rhs => rw [add_assoc _ (F ⬝ᵥ F),show (F ⬝ᵥ F + F ⬝ᵥ F) = (F ⬝ᵥ F + ∑ i, F (a.perm i)*F (a.perm i))
      from congrArg (_ + ·) (Equiv.sum_comp a.perm (fun i => F i * F i)).symm]
    simp only [dotProduct,raw_mul,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ B
    · simp only [hi,single,step,↓reduceIte]
      linarith [mul_nonneg hz (sq_nonneg (F (a.perm i)))]
    simp only [hi,single,step,shifted,↓reduceIte]
    exact le_of_eq (by ring)
  intro i t
  rw [Fintype.sum_eq_single (a.perm i)]
  · simp only [jet,Matrix.of_apply,K,par,raw_mul,raw_drift,single,shifted,step,
      Matrix.smul_apply,smul_eq_mul,raw_row,↓reduceIte]
    split
    · linarith [mul_nonneg hz (sq_nonneg (t-F i))]
    exact le_of_eq (by ring)
  intro j hj
  simp [-raw_kernel,jet,K,raw_row,Ne.symm hj,par]

end Dyson.Core.Offset
