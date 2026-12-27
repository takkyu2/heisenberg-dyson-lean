module
public import Dyson.Core.Shelter.Flux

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

variable {E W : Site L → ℝ}

theorem along_shift (h : Relax.SlopeSq W E) (he : Near 0 y r) :
    ∑ x, |W x^2-W (x+y)^2| ≤ 6*r*√(∑ x, E x)*√(norm2 W) := by
  let A := fun x => |W x-W (x+y)|
  let D := fun x => |W x+W (x+y)|
  have ha : (∑ x, A x^2) ≤ (3*(r:ℝ))^2*∑ x, E x := by
    simpa only [A,sq_abs,sub_sq_comm (W _) (W (_+y))] using h.move he
  have hb : (∑ x, D x^2) ≤ 4*norm2 W := by
    have hh : (∑ x, W (x+y)^2) = ∑ x, W x^2 :=
      Equiv.sum_comp (Equiv.addRight y) (fun i => W i^2)
    have ht := sum_le_sum (s:=univ) (show ∀ i ∈ univ, D i^2 ≤ 2*(W i^2+W (i+y)^2) by
      intro i _
      unfold D;rw [sq_abs];linarith [sq_nonneg (W i-W (i+y))])
    rw [← Finset.mul_sum,sum_add_distrib,hh] at ht
    rw [norm2_eq,l2_sq];linarith
  have heq (x) : |W x^2-W (x+y)^2| = A x*D x := by
    rw [sq_sub_sq,abs_mul,mul_comm]
  simp only [heq]
  apply (sum_mul_le_sqrt_mul_sqrt _ A D).trans
  apply (mul_le_mul (sqrt_le_sqrt ha) (sqrt_le_sqrt hb) (sqrt_nonneg _) (sqrt_nonneg _)).trans
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show √(4:ℝ) = 2 by norm_num]
  exact le_of_eq (by ring)

theorem diagonal_shift (h : Relax.SlopeSq W E) :
    ∑ e : Edge L, |W e.1^2-W (tip e)^2| ≤ 18*√(∑ x, E x)*√(norm2 W) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have he (i : Fin 3) : Near 0 (unitStep L i) 1 := (within _ _).mono
    (by simpa [tip] using steps_tip ((0:Site L),i))
  have hh := sum_le_sum (s:=univ) fun i _ => along_shift h (he i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one,
    mul_one] at hh
  unfold tip
  linarith only [hh]

def QuietFlow (B : Finset (Site L)) (l : Strip L) (a : ℝ) :=
  ∀ W E, Relax.SlopeSq W E →
    |∑ x, W x^2 * axisFlux B l x| ≤ a*√(∑ x, E x)*√(norm2 W) + a/L*norm2 W

theorem tilted_flow (hL : 3 ≤ L) (hp : 0 ≤ p) (hf : Fast p r l)
    (ht : Gauge A r G) (hb : stopAt B l = B) (hc : QuietFlow B l a)
    (h : Relax.SlopeSq W E) :
    |integral (edgeDrive G W) B l| ≤
      (a+72*r^2)*√(∑ x, E x)*√(norm2 W) + a/L*norm2 W := by
  rw [drive_eq hL hb]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hc W E h) (abs_sum_le_sum_abs _ _)).trans
  have hh := mul_le_mul_of_nonneg_left (diagonal_shift h)
    (show 0 ≤ 4*(r:ℝ)*r by positivity)
  rw [Finset.mul_sum] at hh
  have hi (e : Edge L) : |G (tip e)*(W e.1^2-W (tip e)^2)*tally B l e| ≤
      4*(r:ℝ)*r*|W e.1^2-W (tip e)^2| := by
    rw [abs_mul,abs_mul,mul_right_comm]
    have hm := (tally_abs B l e).trans (show (count e l:ℝ) ≤ r from
      by exact_mod_cast hf.count hL hp e)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (ht.small _) hm (abs_nonneg _) (by positivity)) (abs_nonneg _)
  linarith only [(sum_le_sum (s:=univ) (fun _ _ => hi _)).trans hh]

end Dyson.Core.Shelter
