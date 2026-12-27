module
public import Dyson.Core.Bins.Window

@[expose] public section
noncomputable section
namespace Dyson.Core.Bins
open Finset Matrix Function Filter Topology Layer Boundary Process Switches Ledger Sweeps Refresh Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] [NeZero k] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Page L n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {w : ι → Edge L}
open Located Reach Network
variable {R r t₀ d : ℕ} {a b : Point} {S : Point → Prop}
variable {u : Window R} {g : Mark (Edge L)} {h' : Option (Mark (Window R))}
variable {A : M (Site L)}

def first (g : Mark (Edge L)) := (g.1,g.2.1)
def last (g : Mark (Edge L)) := (g.1,g.2.2)
def altered (B : Finset (Site L)) (g : Mark (Edge L)) := refill B (first g) g.2.2

inductive Represents (R : ℕ) (i : Site L) : Mark (Edge L) → Option (Mark (Window R)) → Prop
| seen (c : Mark (Window R)) : Represents R i (onEdge (edge R i) c) (some c)
| hidden (g : Mark (Edge L)) (h : g.1 ∈ Set.range (edge R i) → ¬(g.2.1 ∨ g.2.2)) :
    Represents R i g none

def back (h : Option (Mark (Window R))) (v : Point) :=
  match h with
  | none => v
  | some c => v + change c.1 c.2.1 v

def forward (S : Point → Prop) (h : Option (Mark (Window R))) (v : Point) :=
  match h with
  | none => v
  | some c => v + change c.1 (if S c.1.1.1 ∧ S (roof c.1) then c.2.2 else c.2.1) v

theorem invisible (hs : g.1 ∈ Set.range (edge R i) → ¬(g.2.1 ∨ g.2.2))
    (ha : near 0 a r) (hr : r+1≤R)
    {b : Bool} (hb : b → g.2.1 ∨ g.2.2) :
    addend (g.1,b) (locate i a) = 0 := by
  by_cases ht : Touch (locate i a) g.1
  · simp [addend,mt hb (hs (visible ha hr ht))]
  simp only [Touch,not_or] at ht
  simp [addend,ht.1,ht.2]

theorem Represents.back_eq (he : Represents R i g h') (hL : 2*(R+1)<L)
    (ha : near 0 a r) (hr : r+1≤R) :
    back h' a = a + addend (first g) (locate i a) := by
  cases he with
  | seen c =>
    exact congrArg (a+·) (change_spec hL c.1 _ (ha.mono (by omega)))
  | hidden g h =>
    rw [first,invisible h ha hr (b:=g.2.1) Or.inl,add_zero];rfl

theorem Represents.forward_eq (he : Represents R i g h') (hL : 2*(R+1)<L)
    (ha : near 0 a r) (hr : r+1≤R)
    (hs : ∀ v, near 0 v (r+1) → (S v ↔ locate i v ∉ B)) :
    forward S h' a = a + addend (altered B g) (locate i a) := by
  cases he with
  | hidden g h =>
    change a = a + addend (g.1,if Disjoint B {g.1.1,tip g.1} then g.2.2 else g.2.1) (locate i a)
    rw [invisible h ha hr (by split <;> tauto),add_zero]
  | seen c =>
    let e := edge R i c.1
    simp only [forward,altered,refill,first,onEdge]
    rw [change_spec hL _ _ (ha.mono (by omega))]
    by_cases ht : Touch (locate i a) e
    · have ha₁ : near 0 c.1.1.1 (r+1) ∧ near 0 (roof c.1) (r+1) := by
        have hh : near c.1.1.1 (roof c.1) 1 := by
          simpa only [add_zero,roof] using (unit_near c.1.2).shift c.1.1.1
        rcases ht with ht|ht
        · have he : a = c.1.1.1 := (inj hL i (ha.mono (by omega))
            ((mem_cube.mp c.1.1.2).mono (by omega))).mp ht
          subst a; exact ⟨ha.mono (by omega),ha.trans hh⟩
        · have he : a = roof c.1 := (inj hL i (ha.mono (by omega)) (roof_near _)).mp
            (ht.trans (roof_spec _ _).symm)
          subst a;exact ⟨ha.trans hh.symm,ha.mono (by omega)⟩
      simp only [hs _ ha₁.1,hs _ ha₁.2,roof_spec,disj]
      rfl
    simp only [Touch,not_or] at ht
    simp [addend,show locate i a ≠ (edge R i c.1).1 from ht.1,
      show locate i a ≠ tip (edge R i c.1) from ht.2]

end Dyson.Core.Bins
