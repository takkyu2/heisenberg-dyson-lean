module
public import Dyson.Core.Bins.Signal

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
open Bridge
variable {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}

inductive Replica (R : ℕ) (i : Site L) :
    List (Mark (Edge L)) → List (Mark (Window R)) → Prop
| nil : Replica R i [] []
| cons {g : Mark (Edge L)} {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
    (h' : Option (Mark (Window R))) (he : Represents R i g h')
    (hc : Replica R i X Y) : Replica R i (g::X) (h'.toList ++ Y)

theorem replica {V : List (Date L n)}
    (h : Y.map (onEdge (edge R i)) = (select (edge R i) x y V).map (dated x y)) :
    Replica R i (V.map (dated x y)) Y := by
  induction V generalizing Y with
  | nil =>
    simp [select] at h;subst Y;exact Replica.nil
  | cons a V ih =>
    by_cases hv : InScope (edge R i) x y a
    · cases Y with
      | nil => simp [select,hv] at h
      | cons c Y =>
        have hu : select (edge R i) x y (a::V) = a::select (edge R i) x y V := by simp [select,hv]
        rw [hu,List.map_cons,List.map_cons,List.cons.injEq] at h
        rw [List.map_cons,← h.1]
        exact Replica.cons (some c) (.seen _) (ih h.2)
    have hu : select (edge R i) x y (a::V) = select (edge R i) x y V := by simp [select,hv]
    rw [hu] at h
    exact Replica.cons none (.hidden _ (fun he hb =>
      hv ⟨he,Bool.or_eq_true_iff.mpr hb⟩)) (ih h)

def actual (x y : Page L n) := (dates n (sweep L)).map (dated x y)

def view (R k : ℕ) [NeZero k] (i : Site L) (x y : Page L n) :=
  detected (heard k (edge R i) x) (heard k (edge R i) y)

theorem replay (hk : k ∣ n) (hs : Spaced k (edge R i) x y) :
    Replica R i (actual x y) (view R k i x y) := replica (restored hk hs)

theorem actual_first (x y : Page L n) : (actual x y).map first = logbook x := by
  simp [actual,logbook,weave,List.map_map,Function.comp_def,first,dated]
theorem actual_last (x y : Page L n) : (actual x y).map last = logbook y := by
  simp [actual,logbook,weave,List.map_map,Function.comp_def,last,dated]

def simulate (S : Point → Prop) (a : Point) : List (Mark (Window R)) → Point
  | [] => a
  | c::Y => simulate (S ∘ back (some c)) (forward S (some c) a) Y

theorem simulation (S : Point → Prop) (a : Point) (h' : Option (Mark (Window R)))
    (Y : List (Mark (Window R))) :
    simulate S a (h'.toList++Y) = simulate (S ∘ back h') (forward S h' a) Y := by
  cases h' <;> rfl

end Dyson.Core.Bins
