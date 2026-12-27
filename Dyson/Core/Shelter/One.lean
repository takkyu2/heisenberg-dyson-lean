module
public import Dyson.Core.Shelter.Work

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

variable {h q W E M₀ : ℝ}

theorem fresh_piece (hq : 1 ≤ q) (hs : q*|h| ≤ 1/256) (he : 0 ≤ E)
    (ha : h ≠ 0 → (a-W)^2 ≤ E) :
    q*(32*h^2*a^2) ≤ E+128*q^2*h^2*W^2 := by
  by_cases hh : h=0
  · simp [hh,he]
  linarith [small_shift hq hs a W,ha hh,sq_nonneg (q*h*W)]

theorem local_work (hL : 3 ≤ L) (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (hq : 1 ≤ q) (hs : q*|t*delta G g.1| ≤ 1/256)
    (hf : Vanish (advance B g) F) (he : 0 ≤ E)
    (ha : ∀ x, x=g.1.1 ∨ x=tip g.1 → x ∉ advance B g → t*delta G g.1 ≠ 0 → (F x-W)^2 ≤ E) :
    q*(norm2 (atGate G t p B g F) - norm2 F + strain G t p B g F/4) ≤
      2*q*(t*delta G g.1)*net B g*W^2 +
        (p+fired g.2)*(2*E+256*q^2*(t*delta G g.1)^2*W^2) := by
  rw [gate_eq hL]
  let h := t*delta G g.1
  have hn : 0 ≤ q := by linarith
  have ht : |h| ≤ 1/2 := by change q*|h| ≤ _ at hs; nlinarith [abs_nonneg h]
  have h₁ := ha g.1.1 (Or.inl rfl)
  have h₂ := ha (tip g.1) (Or.inr rfl)
  have hw : 0 ≤ 2*E+256*q^2*h^2*W^2 := by positivity
  by_cases hd : Disjoint B {g.1.1,tip g.1}
  · obtain ⟨hi,hj⟩ := adv_fresh hd
    obtain ⟨hi',hj'⟩ := (disj _ _).mp hd
    have hv := fresh_calc hp hu ht (F g.1.1) (F (tip g.1))
    have hv₁ := fresh_piece hq hs he (h₁ hi)
    have hv₂ := fresh_piece hq hs he (h₂ hj)
    simp only [net,free,hi',hj',↓reduceIte,strain,jumpRate,hd,mix]
    unfold h at *
    linarith only [mul_le_mul_of_nonneg_left hv hn,mul_le_mul_of_nonneg_left hv₁ hp,
      mul_le_mul_of_nonneg_left hv₂ hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (fired g.2)) hw]
  cases hg : g.2
  · simp only [net,strain,jumpRate,hd,↓reduceIte,hg,fired,Bool.false_eq_true,
      Nat.cast_zero,mix,zero_mul,sub_zero,one_mul,add_zero,mul_zero,sub_self,zero_div,zero_add]
    exact mul_nonneg hp hw
  have hv₁ := force_piece (B:=B) (x:=g.1.1) (a:=F (tip g.1)) hq hs he
    (fun hh => hf _ ((adv_left hg).mpr hh)) (fun hh => h₂ fun h' => hh ((adv_left hg).mp h'))
  have hv₂ := force_piece (B:=B) (x:=tip g.1) (a:=F g.1.1) (h:=-h) hq
    (by rwa [abs_neg]) he (fun hh => hf _ ((adv_right hg).mpr hh))
    (fun hh h' => h₁ (fun hm => hh ((adv_right hg).mp hm)) (neg_ne_zero.mp h'))
  simp only [net,strain,jumpRate,hd,↓reduceIte,hg,fired,Nat.cast_one,mix]
  unfold h at *
  linarith only [hv₁,hv₂,mul_nonneg hp hw]

def duration (p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool) (x : Site L) :=
  p*ends g.1 x + if x = shove B g x then 0 else 1

theorem duration_pos (hp : 0 ≤ p) :
    0 ≤ duration p B g x := add_nonneg (mul_nonneg hp (ends_pos _ _)) (by split <;> norm_num)

end Dyson.Core.Shelter
