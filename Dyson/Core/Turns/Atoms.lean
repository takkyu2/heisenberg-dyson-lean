module
public import Dyson.Core.Flight.Long

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


structure Frame (α : Type) (L : ℕ) where
  point : α → ZMod L
  shift : α → ℝ
  tilt : α → ℝ
  rate : ℝ

variable {s : Frame α L} {x y h h' : ℝ}

def link (s : Frame α L) (i j : α) (a b c u v : ℝ) :=
  ∀ l m n p q : ℝ, (∀ d : ℤ, s.point j = s.point i + (d : ZMod L) →
    let e := (d:ℝ)+s.shift j-s.shift i
    let w := s.rate*((d:ℝ)+s.tilt j-s.tilt i)
    0 ≤ l+m*e+n*e^2+p*exp w+q*exp (-w)) →
    0 ≤ l*a+m*b+n*c+p*u+q*v

theorem link.atom {d : ℤ} (h : s.point j = s.point i + (d:ZMod L)) (ha : 0 ≤ a) :
    let e := (d:ℝ)+s.shift j-s.shift i
    let w := s.rate*((d:ℝ)+s.tilt j-s.tilt i)
    link s i j a (a*e) (a*e^2) (a*exp w) (a*exp (-w)) := by
  intro e w l m n p q hf
  have hk : 0 ≤ l+m*e+n*e^2+p*exp w+q*exp (-w) := hf d h
  linarith [mul_nonneg ha hk]

theorem link.zero : link s i j 0 0 0 0 0 := by intro; intros; simp

theorem link.mul (ha : link s i j a b c u v) (hh : link s j k x y z h h') :
    link s i k (a*x) (b*x+a*y) (c*x+2*b*y+a*z) (u*h) (v*h') := by
  intro l m n p q hf
  have hw : 0 ≤ l*a*x + m*(b*x+a*y) + n*(c*x+2*b*y+a*z)+p*(u*h)+q*(v*h') := by
    have he := ha (l*x+m*y+n*z) (m*x+2*n*y) (n*x) (p*h) (q*h') (by
      intro d hd e w
      have ht := hh (l+m*e+n*e^2) (m+2*n*e) n (p*exp w) (q*exp (-w)) (by
        intro d' hd' e' w'
        have hj := hf (d+d') (by rw [Int.cast_add,← add_assoc,← hd,hd'])
        dsimp only at hj
        rw [Int.cast_add,show (d:ℝ)+d'+s.shift k-s.shift i=e+e' by unfold e e'; ring,
          show s.rate*((d:ℝ)+d'+s.tilt k-s.tilt i) = w+w' by unfold w w';ring,
          neg_add,exp_add,exp_add] at hj
        linarith)
      linarith)
    linarith
  rwa [mul_assoc l] at hw

def Bound (s : Frame α L) (K X Y H D : M α) :=
  ∀ i j, link s i j (K i j) (X i j) (Y i j) (H i j) (D i j)

theorem Bound.one (s : Frame α L) : Bound s 1 0 0 1 1 := by
  intro i j
  by_cases h : i=j
  · subst j
    simpa using link.atom (i:=i) (j:=i) (s:=s) (d:=0) (by simp) zero_le_one
  simp [h,link.zero]

theorem Bound.mul (h : Bound s K X Y H D) (g : Bound s P U W B C) :
    Bound s (K*P) (X*P+K*U) (Y*P+(2:ℝ) • (X*U)+K*W) (H*B) (D*C) := by
  intro i j l m n p q hf
  have ht := sum_nonneg (s := univ) fun k _ => (h i k).mul (g k j) l m n p q hf
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
    sum_add_distrib,← Finset.mul_sum,mul_add,mul_assoc] at ht ⊢
  exact ht

end Dyson.Core.Turns
