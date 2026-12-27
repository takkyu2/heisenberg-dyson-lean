module
public import Dyson.Core.Layer.Rotor

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n : ℕ} [NeZero n]

structure Gates (α ι : Type) [DecidableEq α] (n : ℕ) where
  l : ι → α
  r : ι → α
  t : ι → Fin n
  sep : ∀ i j, t i = t j → i ≠ j → Disjoint (endsAt l r i) (endsAt l r j)

namespace Gates
variable (G : Gates α ι n) (x : Bits ι)

def fires (t : Fin n) (a : α) (i : ι) : Prop := G.t i = t ∧ a ∈ endsAt G.l G.r i
def jump (t : Fin n) (a : α) : α :=
  if h : ∃ i, G.fires t a i then
    if x h.choose then Equiv.swap (G.l h.choose) (G.r h.choose) a else a
  else a

theorem unique {t : Fin n} {a : α} {i j : ι} (hi : G.fires t a i) (hj : G.fires t a j) :
    i = j := by
  by_contra he
  exact disjoint_left.mp (G.sep i j (hi.1.trans hj.1.symm) he) hi.2 hj.2

theorem active {t : Fin n} {a : α} {i : ι} (hi : G.fires t a i) :
    G.jump x t a = if x i then Equiv.swap (G.l i) (G.r i) a else a := by
  have he : ∃ j, G.fires t a j := ⟨i,hi⟩
  rw [jump,dite_eq_left he,G.unique he.choose_spec hi]

theorem swap_fires {t : Fin n} {a : α} {i : ι} (hi : G.fires t a i) :
    G.fires t (Equiv.swap (G.l i) (G.r i) a) i := by
  refine ⟨hi.1,?_⟩
  rcases (show a = G.l i ∨ a = G.r i by simpa [endsAt] using hi.2) with rfl|rfl <;>
    simp [endsAt]

theorem invol (t : Fin n) : Involutive (G.jump x t) := by
  intro a
  by_cases he : ∃ i, G.fires t a i
  · obtain ⟨i,hi⟩ := he
    rw [G.active x hi]
    cases hx : x i <;> simp [G.active x (G.swap_fires hi),G.active x hi,hx]
  simp [jump,he]

def gears (t : Fin n) : Equiv.Perm α := (G.invol x t).toPerm

def left (i : ι) := (G.t i,G.l i)
def right (i : ι) := (G.t i,G.r i)

theorem hit (t : Fin n) (a : α) (i : ι) :
    (t,a) ∈ endsAt G.left G.right i ↔ G.fires t a i := by
  simp [endsAt,left,right,fires];grind

theorem action (i : ι) : rotor (G.gears (toggle i x)) =
    rotor (G.gears x) * Equiv.swap (G.left i) (G.right i) := by
  ext ⟨t,a⟩ : 1
  by_cases hi : G.fires t a i
  · obtain ⟨rfl,ha⟩ := hi
    have hl : G.fires (G.t i) (G.l i) i := ⟨rfl,by simp [endsAt]⟩
    have hr : G.fires (G.t i) (G.r i) i := ⟨rfl,by simp [endsAt]⟩
    rcases (show a = G.l i ∨ a = G.r i by simpa [endsAt] using ha) with rfl|rfl
    · change _ = (rotor _) (Equiv.swap _ _ (G.left i))
      rw [Equiv.swap_apply_left]
      change (_,G.jump _ _ _) = (_,G.jump _ _ _)
      cases hx : x i <;> simp [right,G.active _ hl,G.active _ hr,hx]
    · change _ = (rotor _) (Equiv.swap _ _ (G.right i))
      rw [Equiv.swap_apply_right]
      change (_,G.jump _ _ _) = (_,G.jump _ _ _)
      cases hx : x i <;> simp [left,G.active _ hl,G.active _ hr,hx]
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
    (fun h => hi ((G.hit _ _ _).mp (by rw [h];simp [endsAt])))
    (fun h => hi ((G.hit _ _ _).mp (by rw [h];simp [endsAt])))]
  change (t+1,G.jump _ _ _) = (t+1,G.jump _ _ _)
  congr 1
  by_cases he : ∃ j, G.fires t a j
  · obtain ⟨j,hj⟩ := he
    rw [G.active _ hj,G.active _ hj,toggle_other (show j ≠ i from fun h => hi (h ▸ hj))]
  simp [jump,he]

def panel : Panel (Fin n × α) ι where
  l := G.left
  r := G.right
  wire y := rotor (G.gears y)
  shape i j h := disjoint_left.mpr (by
    rintro ⟨t,a⟩ hi hj
    exact h (G.unique ((G.hit _ _ _).mp hi) ((G.hit _ _ _).mp hj)))
  act i y := G.action y i

theorem Wt_eq (z : ℝ) : Wt G.panel z x = Z (fun _ => z^n) (partialRun (G.gears x) n) :=
  rotor_Z _ _

end Gates

end Dyson.Core.Layer
