module
public import Dyson.Core.Shelter.Gate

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

def free (B : Finset (Site L)) (x : Site L) : ℝ := if x ∈ B then 0 else 1
def net (B : Finset (Site L)) (g : Edge L × Bool) :=
  (fired g.2:ℝ)*(free B g.1.1 - free B (tip g.1))

def strain (G : Site L → ℝ) (t p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool)
    (F : Site L → ℝ) :=
  let i := g.1.1
  let j := tip g.1
  let h := t*delta G g.1
  jumpRate p B g * ((if Disjoint B {i,j} then (F i-F j)^2 else 0) +
    h^2*(F i^2+F j^2))

theorem strain_pos (hp : 0 ≤ p) : 0 ≤ strain G t p B g F := by
  unfold strain jumpRate; dsimp only; split <;> positivity

theorem gate_eq (hL : 3 ≤ L) (G : Site L → ℝ) (t p : ℝ) (B : Finset (Site L))
    (g : Edge L × Bool) (F : Site L → ℝ) :
    let i := g.1.1
    let j := tip g.1
    let h := t*delta G g.1
    let q := jumpRate p B g
    norm2 (atGate G t p B g F) - norm2 F =
      mix q h (F i) (F j) ^2 + mix q (-h) (F j) (F i) ^2 - (F i^2+F j^2) := by
  intro i j h q
  rw [norm2,norm2,dotProduct,dotProduct,← Finset.sum_sub_distrib]
  let V := atGate G t p B g F
  have he (x : Site L) : V x * V x - F x * F x =
      (if x=i then V i^2-F i^2 else 0) + if x=j then V j^2-F j^2 else 0 := by
    have hi : i ≠ j := endpoints hL _
    by_cases hx : x=i
    · subst x; simp [hi,sq]
    by_cases hy : x=j
    · subst x; simp [Ne.symm hi,sq]
    simp only [V,hx,hy,apart hx hy,↓reduceIte,sub_self,add_zero]
  change (∑ x, (V x*V x-F x*F x)) = _
  simp only [he,sum_add_distrib,Fintype.sum_ite_eq',V,i,j,left,right hL,h,q]
  ring

theorem force_piece {h q w E : ℝ} (hq : 1 ≤ q) (hs : q*|h| ≤ 1/256) (he : 0 ≤ E)
    (h₁ : x ∈ B → a = 0) (h₂ : x ∉ B → h ≠ 0 → (a-w)^2 ≤ E) :
    q*((exp h*a)^2 + h^2*a^2/4 - a^2) ≤
      2*q*h*free B x*w^2+E+128*q^2*h^2*w^2 := by
  by_cases hx : x ∈ B
  · simp [h₁ hx,free,hx]
    positivity
  by_cases hh : h=0
  · simp [hh,he]
  rw [free,ite_eq_right_iff.mpr (by tauto),mul_one]
  linarith only [force_calc hq hs a w,h₂ hx hh]

theorem adv (g : Edge L × Bool) (B : Finset (Site L)) (x : Site L) :
    Bridge.flip g x ∈ advance B g ↔ x ∈ B := by
  simp [advance]

theorem adv_left (hg : g.2 = true) : tip g.1 ∈ advance B g ↔ g.1.1 ∈ B := by
  simpa [Bridge.flip,hg] using adv g B g.1.1
theorem adv_right (hg : g.2 = true) : g.1.1 ∈ advance B g ↔ tip g.1 ∈ B := by
  simpa [Bridge.flip,hg] using adv g B (tip g.1)
theorem adv_fresh (hd : Disjoint B {g.1.1,tip g.1}) :
    g.1.1 ∉ advance B g ∧ tip g.1 ∉ advance B g := by
  obtain ⟨ha,hb⟩ := (disj _ _).mp hd
  cases hg : g.2
  · simp [advance,Bridge.flip,hg,ha,hb]
  exact ⟨fun h => hb ((adv_right hg).mp h),fun h => ha ((adv_left hg).mp h)⟩

end Dyson.Core.Shelter
