module
public import Dyson.Core.Ledger.Predict

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}
variable [NeZero k] {u : Sheet (Edge L) (k*m)} {b : Fin k} {v : Point}

abbrev Bond := Point × Fin 3
abbrev Watch := (Option Arm) × Arm

def nearEdge (v : Point) (a : Arm) : Bond := (if a.2 then v else ray v a 1,a.1)
def here (x : Site L) (a : Arm) : Edge L :=
  (if a.2 then x else x-unitStep L a.1,a.1)
def across (x : Site L) (a : Arm) : Site L :=
  if a.2 then x+unitStep L a.1 else x-unitStep L a.1

def monitor (x : Site L) (i : Watch) := here (i.1.elim x (across x)) i.2
def Touch (x : Site L) (e : Edge L) := x=e.1 ∨ x=tip e

theorem across_spec (L : ℕ) (v : Point) (a : Arm) :
    proj L (ray v a 1) = across (proj L v) a := by
  funext i
  by_cases h : i=a.1
  · subst i
    cases hb : a.2 <;> simp [proj,ray,across,hb,unitStep]
  cases hb : a.2 <;> simp [proj,ray,across,hb,unitStep,h]

theorem near_spec (L : ℕ) (v : Point) (a : Arm) :
    spot (0:Site L) (nearEdge v a) = here (proj L v) a := by
  cases hb : a.2 <;> simp [spot,nearEdge,here,hb,across_spec,across]

theorem ends (x : Site L) (a : Arm) :
    Touch x (here x a) ∧ edgeSwap (here x a) x = across x a := by
  cases hb : a.2
  · have he : tip (here x a) = x := by simp [tip,here,hb]
    rw [edgeSwap,← show Equiv.swap (here x a).1 (tip (here x a)) x =
      Equiv.swap (here x a).1 (tip (here x a)) x from rfl,he,Equiv.swap_apply_right]
    exact ⟨Or.inr he.symm,by simp [here,across,hb]⟩
  have he : (here x a).1 = x := by simp [here,hb]
  rw [edgeSwap,he,Equiv.swap_apply_left]
  exact ⟨Or.inl he.symm,by simp [here,across,tip,hb]⟩

theorem arms {x : Site L} {e : Edge L} (he : Touch x e) : ∃ a, here x a = e := by
  rcases he with rfl|rfl
  · exact ⟨(e.2,true),rfl⟩
  exact ⟨(e.2,false),by simp [here,tip]⟩

theorem monitor_base {x : Site L} {e : Edge L} (he : Touch x e) : e ∈ Set.range (monitor x) := by
  obtain ⟨a,ha⟩ := arms he
  exact ⟨(none,a),ha⟩

theorem monitor_next {x : Site L} {e : Edge L} (a : Arm)
    (he : Touch (across x a) e) : e ∈ Set.range (monitor x) := by
  obtain ⟨b,hb⟩ := arms he
  exact ⟨(some a,b),hb⟩

def Alert (k : ℕ) := Fin k → Bond → Prop
def move (P : Bond → Prop) (v : Point) : Point :=
  if h : ∃ a, P (nearEdge v a) then ray v h.choose 1 else v

def scout (P : Alert k) (v : Point) : ℕ → Point
  | 0 => v
  | j+1 => if h : j<k then move (P ⟨j,h⟩) (scout P v j) else v

def heard (r : Scenario L k) : Alert k := fun b e => (b,spot (0:Site L) e) ∈ r

theorem scout_short (P : Alert k) (v : Point) (j : ℕ) : near v (scout P v j) j := by
  induction j with
  | zero => exact near_self _ _
  | succ j ih =>
    rw [scout];split
    · rw [move];split
      · exact ih.trans (ray_near _ _ _)
      exact ih.mono (by omega)
    exact near_self _ _

end Dyson.Core.Ledger
