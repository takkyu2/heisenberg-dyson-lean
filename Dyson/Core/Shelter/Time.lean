module
public import Dyson.Core.Shelter.One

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

variable {h : ℝ}

theorem alteration (_hp : 0 ≤ p) (hh : |h| ≤ 1/2) (a b : ℝ) :
    (mix p h a b-a)^2 ≤ p*(8*(p*((a-b)^2+h^2*(a^2+b^2)))) := by
  unfold mix
  linarith only [deviation (p:=p) hh a b,sq_nonneg (p*(a-b)),sq_nonneg (p*h*a)]

theorem forced (hp : 0 ≤ p) (hh : |h| ≤ 1/2) (a b : ℝ) :
    (mix 1 h a b-b)^2 ≤ (p+1)*(8*(h^2*(a^2+b^2))) := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le (show |h| ≤ 1 by linarith)) 2
  rw [sq_abs,mul_pow,sq_abs] at ht
  unfold mix
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg b),
    sq_nonneg (h*a),sq_nonneg (h*b),show 0 ≤ p*(h^2*(a^2+b^2)) by positivity]

theorem time_gate (hL : 3 ≤ L) (hp : 0 ≤ p)
    (hh : |t*delta G g.1| ≤ 1/2) (F : Site L → ℝ) (B : Finset (Site L)) (x : Site L) :
    (atGate G t p B g F x-F (shove B g x))^2 ≤
      duration p B g x * (8*ends g.1 x*strain G t p B g F) := by
  have he := endpoints hL g.1
  have hr : |-(t*delta G g.1)| ≤ 1/2 := by rwa [abs_neg]
  by_cases hx : x=g.1.1
  · subst x
    rw [left]
    by_cases hd : Disjoint B {g.1.1,tip g.1}
    · simpa only [jumpRate,duration,shove,hd,↓reduceIte,ends_eq,he,Equiv.Perm.one_apply,
        add_zero,strain,mul_one] using alteration hp hh (F g.1.1) (F (tip g.1))
    cases hg : g.2
    · simp [jumpRate,hd,hg,fired,mix,strain,shove,Bridge.flip]
    simpa only [jumpRate,duration,shove,Bridge.flip,hd,hg,↓reduceIte,ends_eq,he,
      Equiv.swap_apply_left,add_zero,zero_add,strain,mul_one,one_mul,fired,Nat.cast_one]
      using forced hp hh (F g.1.1) (F (tip g.1))
  by_cases hy : x=tip g.1
  · subst x
    rw [right hL]
    by_cases hd : Disjoint B {g.1.1,tip g.1}
    · simpa only [jumpRate,duration,shove,hd,↓reduceIte,ends_eq,hx,Equiv.Perm.one_apply,
        add_zero,zero_add,strain,mul_one,neg_sq,sub_sq_comm (F (tip g.1)),add_comm (F (tip g.1)^2)]
        using alteration hp hr (F (tip g.1)) (F g.1.1)
    cases hg : g.2
    · simp [jumpRate,hd,hg,fired,mix,strain,shove,Bridge.flip]
    simpa only [jumpRate,duration,shove,Bridge.flip,hd,hg,↓reduceIte,ends_eq,hx,neg_sq,
      Equiv.swap_apply_right,add_zero,zero_add,strain,mul_one,one_mul,fired,Nat.cast_one,
      add_comm (F (tip g.1)^2)] using forced hp hr (F (tip g.1)) (F g.1.1)
  have hf : shove B g x = x := by
    unfold shove Bridge.flip;split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hx hy]
  rw [apart hx hy,hf,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (duration_pos hp) (mul_nonneg (mul_nonneg (by norm_num) (ends_pos _ _))
    (strain_pos hp))

theorem shove_mem (B : Finset (Site L)) (g : Edge L × Bool) (x : Site L) :
    shove B g x ∈ advance B g ↔ x ∈ B := by
  rw [shove]
  split
  next hd =>
    obtain ⟨hi,hj⟩ := adv_fresh hd
    obtain ⟨ha,hb⟩ := (disj _ _).mp hd
    by_cases hx : x=g.1.1
    · simp [hx,hi,ha]
    by_cases hy : x=tip g.1
    · simp [hy,hj,hb]
    cases hg : g.2 <;> simpa [Bridge.flip,hg,Equiv.swap_apply_of_ne_of_ne hx hy] using adv g B x
  exact adv g B x

theorem drag_mem (B : Finset (Site L)) (l : Strip L) (x : Site L) :
    drag B l x ∈ stopAt B l ↔ x ∈ B := by
  induction l generalizing B x with
  | nil => rfl
  | cons g l ih =>
    change drag (advance B g) l (shove B g x) ∈ stopAt (advance B g) l ↔ x ∈ B
    rw [ih,shove_mem]

end Dyson.Core.Shelter
