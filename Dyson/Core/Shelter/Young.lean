module
public import Dyson.Core.Shelter.Averages

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelter
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Real Sweeps Dilute Bridge Dyson.Core.Geometry Offset
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L n d k r j m R : ℕ} [NeZero L] {A : Site L → Prop} {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z t a c : ℝ} {F G V : Site L → ℝ}

def multiplier (s : ℝ) (r : ℕ) (g : ℝ) := 1+192*(s+r)*g

def leakage (L r : ℕ) (s a T g : ℝ) :=
  32*T^2*(a+72*r^2)^2*g + 2*T*(a/L) + (s+r)*768*multiplier s r g*T^2*(9*r)^2

theorem leakage_pos (hs : 0 ≤ s) (ha : 0 ≤ a) (ht : 0 ≤ t) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ leakage L r s a t g := by unfold leakage multiplier; positivity

theorem balance {q g D P Z A Y W : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hd : 0 ≤ D) (hp : 0 ≤ P) (hz : 0 ≤ Z)
    (hh : q = multiplier s r g) (he : P ≤ g*D)
    (hw : |W| ≤ (a+72*r^2)*√P*√Z+a/L*Z)
    (hc : D/8-2*A ≤ Y)
    (hf : q*Y ≤ 2*q*t*W+(s+r)*(6*g*D+768*q^2*t^2*(9*r)^2*Z)) :
    -A ≤ leakage L r s a |t| g * Z := by
  have hq : 0 < q := by rw [hh,multiplier];positivity
  let b := a+72*r^2
  have h1 : |t| * b*√P*√Z*2 ≤ D/32+32*t^2*b^2*g*Z := by
    have ht : 0 ≤ |t| * b := by unfold b;positivity
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) ht)
      (sqrt_nonneg Z)
    rw [sqrt_mul hg] at hm
    have hy := sq_nonneg (√D-32*|t| * b*√g*√Z)
    rw [sub_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt hd,sq_sqrt hg,sq_sqrt hz,sq_abs] at hy
    linarith only [hy,hm]
  have h2 := (le_abs_self (t*W)).trans (le_trans (abs_mul t W).le
    (mul_le_mul_of_nonneg_left hw (abs_nonneg t)))
  have h3 : (s+r)*(6*g*D) ≤ q*(D/32) := by rw [hh,multiplier]; linarith
  have h4 : 0 ≤ D/16 := by positivity
  have h5 := mul_le_mul_of_nonneg_left hc hq.le
  have h6 := mul_le_mul_of_nonneg_left h2 hq.le
  have h7 := mul_le_mul_of_nonneg_left h1 hq.le
  have h8 := mul_le_mul_of_nonneg_left h4 hq.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*q by positivity)
  have h9 := mul_nonneg hq.le (mul_nonneg (leakage_pos (L:=L) (r:=r) hs ha (abs_nonneg t) hg) hz)
  unfold leakage at h9 ⊢
  rw [← hh,sq_abs] at h9 ⊢
  unfold b at h7
  linarith only [hf,h3,h5,h6,h7,h8,h9]

theorem deposited (G : Site L → ℝ) (t p : ℝ) (F : Site L → ℝ)
    (B : Finset (Site L)) (l : Strip L) :
    (∑ x, deposit G t p F B l x) = norm2 F + norm2 (send G t p F B l)
      - 2*(F ⬝ᵥ send G t p F B l) + 2*spent G t p F B l := by
  simp only [deposit,sum_add_distrib,ledger_sum,norm2,dotProduct,sub_sq,sum_sub_distrib,
    ← Finset.mul_sum,mul_assoc]
  simp only [pow_two];ring

end Dyson.Core.Shelter
