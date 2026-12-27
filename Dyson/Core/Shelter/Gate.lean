module
public import Dyson.Core.Shelter.Taylor
public import Dyson.Core.Shelter.Rush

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

def jumpRate (p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool) : ℝ :=
  if Disjoint B {g.1.1,tip g.1} then p else fired g.2

def mix (p t a b : ℝ) := (1-p)*a+p*exp t*b

def atGate (G : Site L → ℝ) (t p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool)
    (F : Site L → ℝ) :=
  let i := g.1.1
  let j := tip g.1
  let q := jumpRate p B g
  let h := t*delta G g.1
  fun x => if x = i then mix q h (F i) (F j)
    else if x = j then mix q (-h) (F j) (F i) else F x

theorem left (G : Site L → ℝ) (t p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool)
    (F : Site L → ℝ) : atGate G t p B g F g.1.1 =
    mix (jumpRate p B g) (t*delta G g.1) (F g.1.1) (F (tip g.1)) := by simp [atGate]

theorem right (hL : 3 ≤ L) (G : Site L → ℝ) (t p : ℝ) (B : Finset (Site L))
    (g : Edge L × Bool) (F : Site L → ℝ) : atGate G t p B g F (tip g.1) =
    mix (jumpRate p B g) (-(t*delta G g.1)) (F (tip g.1)) (F g.1.1) := by
  simp [atGate,Ne.symm (endpoints hL _)]

theorem apart (hx : x ≠ g.1.1) (hy : x ≠ tip g.1) :
    atGate G t p B g F x = F x := by simp [atGate,hx,hy]

theorem tilted_gate (hL : 3 ≤ L) (G : Site L → ℝ) (t p : ℝ) (B : Finset (Site L))
    (g : Edge L × Bool) (F : Site L → ℝ) :
    atGate G t p B g F = alter G t (Tilt.burst g.1 p B g.2 t) *ᵥ F := by
  let R := alter G t (Network.wire t (bond g.1))
  have hi : alter G t (1 : M (Site L)) = 1 := by
    ext i j
    by_cases h : i=j <;> simp [alter,Matrix.one_apply,h]
  have he : alter G t (Tilt.burst g.1 p B g.2 t) = blend (jumpRate p B g) 1 R := by
    unfold Tilt.burst jumpRate
    split
    · rw [alter_blend,hi]
    cases hr : g.2 <;> simp [R,fire,Network.blend,fired,hi]
  have hv (i : Site L) : (R *ᵥ F) i =
      exp (t*shifted G (bond g.1) i) * F ((bond g.1).perm i) := by
    simp only [R,mulVec,dotProduct,alter,Network.wire,Matrix.of_apply,ite_mul,zero_mul,
      Fintype.sum_ite_eq]
    rw [← exp_add,Offset.shifted,Arc.d]
    congr 2
    ring
  rw [he,Network.blend,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,← mul_assoc]
  have hx := endpoints hL g.1
  by_cases h : i=g.1.1
  · subst i
    simp only [left,mix,Offset.shifted,Arc.d,bond,Equiv.swap_apply_left,hx,↓reduceIte,sub_zero,delta]
  by_cases h' : i=tip g.1
  · subst i
    simp only [right hL,mix,Offset.shifted,Arc.d,bond,Equiv.swap_apply_right,h,↓reduceIte,
      Int.cast_sub,Int.cast_zero,delta]
    rw [show t*(0-(axis g.1:ℝ)+G g.1.1-G (tip g.1)) =
      -(t*((axis g.1:ℝ)+G (tip g.1)-G g.1.1)) by ring]
  rw [apart h h']
  simp only [Offset.shifted,Arc.d,bond,Equiv.swap_apply_of_ne_of_ne h h',h,h',↓reduceIte,
    sub_self,Int.cast_zero,zero_add,mul_zero,exp_zero]
  ring

def Vanish (B : Finset (Site L)) (F : Site L → ℝ) := ∀ i ∈ B, F i = 0

theorem Vanish.back (hL : 3 ≤ L) (h : Vanish (advance B g) F) :
    Vanish B (atGate G t p B g F) := by
  intro i hi
  have hf := h _ (mem_image_of_mem (Bridge.flip g) hi)
  by_cases hd : Disjoint B {g.1.1,tip g.1}
  · obtain ⟨hx,hy⟩ := (disj _ _).mp hd
    have ha : i ≠ g.1.1 := fun he => hx (he ▸ hi)
    have hb : i ≠ tip g.1 := fun he => hy (he ▸ hi)
    rw [apart ha hb]
    cases hr : g.2 <;> simpa [Bridge.flip,hr,Equiv.swap_apply_of_ne_of_ne ha hb] using hf
  by_cases hx : i=g.1.1
  · subst i;rw [left]
    cases hg : g.2 <;> simp [Bridge.flip,hg] at hf <;> simp [jumpRate,hd,hg,mix,fired,hf]
  by_cases hy : i=tip g.1
  · subst i;rw [right hL]
    cases hg : g.2 <;> simp [Bridge.flip,hg] at hf <;> simp [jumpRate,hd,hg,mix,fired,hf]
  rw [apart hx hy]
  cases hr : g.2 <;> simpa [Bridge.flip,hr,Equiv.swap_apply_of_ne_of_ne hx hy] using hf

end Dyson.Core.Shelter
