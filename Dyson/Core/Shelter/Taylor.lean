module
public import Dyson.Core.Shelter.Island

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

variable {q h v x₀ y₀ w₀ : ℝ}

theorem exponential (hh : |h| ≤ 1/2) :
    exp h ^ 2 ≤ 1+2*h+4*h^2 := by
  rw [← exp_nat_mul,Nat.cast_ofNat]
  have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (x:=2*h) (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith))).2
  linarith

theorem deviation (hh : |h| ≤ 1/2) (a b : ℝ) :
    ((1-p)*a+p*exp h*b-a)^2 ≤ 2*p^2*((a-b)^2 + 4*h^2*b^2) := by
  have hm := abs_exp_sub_one_le (show |h| ≤ 1 by linarith)
  have he : (exp h-1)^2 ≤ 4*h^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs,mul_pow,sq_abs] at this
    linarith
  have hj := mul_le_mul_of_nonneg_right he (sq_nonneg (p*b))
  linarith [sq_nonneg (p*((a-b)+(exp h-1)*b))]

theorem fresh_calc (hp : 0 ≤ p) (hu : p ≤ 1/2) (hh : |h| ≤ 1/2) (a b : ℝ) :
    ((1-p)*a+p*exp h*b)^2 + ((1-p)*b+p*exp (-h)*a)^2 +
      p*((a-b)^2 + h^2*(a^2+b^2))/4 ≤
      a^2+b^2+32*p*h^2*(a^2+b^2) := by
  have hh' : |-h| ≤ 1/2 := by rwa [abs_neg]
  have hc : |exp h+exp (-h)-2| ≤ 2*h^2 := by
    have h₁ := abs_le.mp (abs_exp_sub_one_sub_id_le (show |h| ≤ 1 by linarith))
    have h₂ := abs_le.mp (abs_exp_sub_one_sub_id_le (show |-h| ≤ 1 by linarith))
    rw [abs_le]; constructor <;> linarith
  have ha : 2*(exp h+exp (-h)-2)*a*b ≤ 2*h^2*(a^2+b^2) := by
    have ht : 2*|a| * |b| ≤ a^2+b^2 := by nlinarith [sq_abs a,sq_abs b,sq_nonneg (|a|-|b|)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*|a| * |b| by positivity),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*h^2 by positivity)]
  have hb : 2*h*(b^2-a^2) ≤ (a-b)^2/2 + 4*h^2*(a^2+b^2) := by
    linarith [sq_nonneg (b-a-2*h*(b+a)),sq_nonneg (h*(a-b))]
  have hd : (exp h^2-1)*b^2+(exp (-h)^2-1)*a^2 ≤
      (a-b)^2/2 + 8*h^2*(a^2+b^2) := by
    linarith [mul_le_mul_of_nonneg_right (exponential hh) (sq_nonneg b),
      mul_le_mul_of_nonneg_right (exponential hh') (sq_nonneg a)]
  have ht := mul_le_mul_of_nonneg_left ha (show 0 ≤ p*(1-p) by nlinarith)
  have hx := mul_le_mul_of_nonneg_left hd (sq_nonneg p)
  have hx₁ := mul_le_mul_of_nonneg_right (show 2*p^2 ≤ p by nlinarith) (sq_nonneg (a-b))
  have hx₂ := mul_le_mul_of_nonneg_right (show 2*p^2 ≤ p by nlinarith)
    (show 0 ≤ h^2*(a^2+b^2) by positivity)
  linarith only [ht,hx,hx₁,hx₂,show 0 ≤ p*(a-b)^2 by positivity,
    show 0 ≤ p*h^2*(a^2+b^2) by positivity]

theorem small_shift (hq : 1 ≤ q) (hs : q*|h| ≤ 1/256) (a w : ℝ) :
    q*(32*h^2*a^2) ≤ (a-w)^2/4 + 64*q^2*h^2*w^2 := by
  have hp : 0 ≤ q := by linarith
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ q*|h|) hs 2
  rw [mul_pow,sq_abs] at ht
  have hb : 0 ≤ q^2*h^2*(a-2*w)^2 := by positivity
  linarith only [hb,mul_le_mul_of_nonneg_right ht (sq_nonneg (a-w)),
    mul_le_mul_of_nonneg_right (show q ≤ q^2 by nlinarith) (show 0 ≤ h^2*a^2 by positivity),
    sq_nonneg (a-w)]

theorem force_calc (hq : 1 ≤ q) (hs : q*|h| ≤ 1/256) (a w : ℝ) :
    q*((exp h*a)^2 + h^2*a^2/4 - a^2) ≤
      2*q*h*w^2+(a-w)^2+128*q^2*h^2*w^2 := by
  have hp : 0 ≤ q := by linarith
  have he : |h| ≤ 1/2 := by nlinarith [abs_nonneg h]
  have hf := mul_le_mul_of_nonneg_right (exponential he) (show 0 ≤ q*a^2 by positivity)
  have ht := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self h) hp).trans hs) (sq_nonneg (a-w))
  linarith only [small_shift hq hs a w,hf,ht,sq_nonneg (a-w-4*q*h*w),
    sq_nonneg (a-w),show 0 ≤ q*h^2*a^2 by positivity,sq_nonneg (q*h*w)]

end Dyson.Core.Shelter
