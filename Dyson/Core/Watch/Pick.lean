module
public import Dyson.Core.Watch.Stalk

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k m q j r R d : ℕ} [NeZero L] [NeZero k] {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {φ : Filter Model}
variable {i : Site L} {a v : Point} {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
variable {e : Edge L} {g : Edge L × Bool} {x y : Page L n}
attribute [local irreducible] Geometry.ball Geometry.cube
variable {S T : Region} {A : Site L → Prop} {u : Point} {t : Tag Prop}

def found (r : ℕ) (S : Region) := ∃ v, near 0 v r ∧ S v

def localSet (r : ℕ) (S : Region) := {v | near 0 v r ∧ S v}

def selectAt (r : ℕ) (S : Region) :=
  if h : (localSet r S).Nonempty then h.choose else 0

def pick (S : Region) (r : ℕ) :=
  if h : ∃ j, j ≤ r ∧ found j S then selectAt (Nat.find h) S else 0

theorem compact (h : found r S) :
    pick S r = selectAt (Nat.find (show ∃ j, found j S from ⟨r,h⟩)) S := by
  have he : ∃ j, found j S := ⟨r,h⟩
  have hg : ∃ j, j ≤ r ∧ found j S := ⟨r,le_rfl,h⟩
  have hc : Nat.find hg = Nat.find he := le_antisymm
    (Nat.find_min' _ ⟨Nat.find_min' _ h,Nat.find_spec he⟩)
    (Nat.find_min' _ (Nat.find_spec hg).2)
  rw [pick,dite_eq_left hg,hc]

theorem pick_small (h : found r S) (hb : r ≤ R) :
    pick S R = pick S r ∧ near 0 (pick S R) r ∧ S (pick S R) := by
  have hh : found R S := h.imp fun _ h => ⟨h.1.mono hb,h.2⟩
  have he : ∃ j, found j S := ⟨r,h⟩
  have ht : (localSet (Nat.find he) S).Nonempty := Nat.find_spec he
  rw [compact h,compact hh,selectAt,dite_eq_left ht]
  exact ⟨rfl,ht.choose_spec.1.mono (Nat.find_min' he h),ht.choose_spec.2⟩

theorem pick_local (he : ∀ v, near 0 v r → (S v ↔ T v)) : pick S r = pick T r := by
  have h (n : ℕ) (hn : n ≤ r) : localSet n S = localSet n T := by
    ext a; exact and_congr_right fun ha => he a (ha.mono hn)
  have ht : (fun j => j ≤ r ∧ found j S) = (fun j => j ≤ r ∧ found j T) := by
    funext j;apply propext;apply and_congr_right;intro hj
    change (localSet j S).Nonempty ↔ (localSet j T).Nonempty
    rw [h j hj]
  unfold pick
  by_cases hS : ∃ j, j ≤ r ∧ found j S
  · have hT : ∃ j, j ≤ r ∧ found j T := (congrArg _root_.Exists ht) ▸ hS
    have hn : Nat.find hS = Nat.find hT := by
      refine le_antisymm (Nat.find_min' _ ?_) (Nat.find_min' _ ?_)
      · exact (congrFun ht _).symm ▸ Nat.find_spec hT
      exact (congrFun ht _) ▸ Nat.find_spec hS
    rw [dite_eq_left hS,dite_eq_left hT,hn]
    exact congrArg (fun U : Set Point => if h : U.Nonempty then h.choose else 0) (h _ (Nat.find_spec hT).1)
  have hT : ¬∃ j, j ≤ r ∧ found j T := fun h => hS ((congrArg _root_.Exists ht).symm ▸ h)
  rw [dite_eq_right hS,dite_eq_right hT]

theorem pick_known (ht : Known φ t) (r : ℕ) : Known φ (fun _ a => pick (mask a t) r) :=
  limited ht r (fun A => pick A r) fun _ _ => pick_local

end Dyson.Core.Watch
