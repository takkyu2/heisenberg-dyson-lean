module
public import Dyson.Core.Reach.Bounds

@[expose] public section
noncomputable section
namespace Dyson.Core.Reach
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open Refresh Network Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {r u : Strip L} {g c : Edge L × Bool}
variable {v : List ι} {a : ι → Edge L} {f d : Bits ι}

open Dyson.Core.Geometry

def axisVec (e : Edge L) : Point := Pi.single e.2 1

def addend (g : Edge L × Bool) (i : Site L) : Point :=
  if g.2 then (if i = g.1.1 then axisVec g.1 else 0) - (if i=tip g.1 then axisVec g.1 else 0)
  else 0

def count (g : Edge L × Bool) (i : Site L) : ℕ := if Bridge.flip g i = i then 0 else 1

def length : Strip L → Site L → ℕ
  | [],_ => 0
  | g::u,i => count g i + length u (Bridge.flip g i)

def vector : Strip L → Site L → Point
  | [],_ => 0
  | g::u,i => addend g i + vector u (Bridge.flip g i)

theorem play_cons (g : Edge L × Bool) (r : Strip L) :
    (play (g::r)).perm = (play r).perm * Bridge.flip g := by
  rcases g with ⟨e,b⟩
  cases b <;> rfl

theorem axis_value (e : Edge L) : axisVec e 0 = axis e := by
  by_cases h : e.2 = 0 <;> simp [axisVec,axis,h,Ne.symm]

theorem addend_value (g : Edge L × Bool) (i : Site L) :
    addend g i 0 = (fire g.1 g.2).disp i := by
  rcases g with ⟨e,b⟩
  cases b <;> simp [fire,addend,bond,idle,ite_apply,axis_value]

theorem vector_zero (r : Strip L) (i : Site L) :
    vector r i 0 = (play r).disp i := by
  induction r generalizing i with
  | nil => rfl
  | cons g r ih =>
    rw [vector,Pi.add_apply,addend_value,ih,play]
    rcases g with ⟨e,b⟩
    cases b <;> rfl

theorem proj_axis (e : Edge L) : proj L (axisVec e) = unitStep L e.2 := by
  funext i
  by_cases h : i=e.2 <;> simp [proj,axisVec,unitStep,h]

theorem proj_addend (hL : 3 ≤ L) (g : Edge L × Bool) (i : Site L) :
    i + proj L (addend g i) = Bridge.flip g i := by
  rcases g with ⟨e,_|_⟩
  · simp [addend,Bridge.flip]
  have he := endpoints hL e
  by_cases h : i=e.1
  · subst i; simp [addend,Bridge.flip,he,proj_axis];rfl
  by_cases hh : i=tip e
  · subst i; simp [addend,Bridge.flip,h,proj_axis];unfold tip;abel
  simp [addend,Bridge.flip,h,hh,Equiv.swap_apply_of_ne_of_ne]

theorem proj_vector (hL : 3 ≤ L) (r : Strip L) (i : Site L) :
    i + proj L (vector r i) = (play r).perm i := by
  induction r generalizing i with
  | nil => simp [vector,play,idle]
  | cons g r ih =>
    rw [vector,map_add,← add_assoc,proj_addend hL,ih,play_cons];rfl

theorem short_addend (hL : 3 ≤ L) (g : Edge L × Bool) (i : Site L) :
    near 0 (addend g i) (count g i) := by
  rcases g with ⟨e,_|_⟩
  · intro k;simp [addend,count,Bridge.flip]
  have h := endpoints hL e
  by_cases he : i=e.1
  · subst i; intro k;by_cases hk : k=e.2 <;>
      simp [count,addend,Bridge.flip,h,h.symm,axisVec,hk]
  by_cases ht : i=tip e
  · subst i; intro k;by_cases hk : k=e.2 <;>
      simp [count,addend,Bridge.flip,h,h.symm,axisVec,hk]
  intro k;simp [count,addend,Bridge.flip,he,ht,Equiv.swap_apply_of_ne_of_ne]

theorem short_vector (hL : 3 ≤ L) (r : Strip L) (i : Site L) :
    near 0 (vector r i) (length r i) := by
  induction r generalizing i with
  | nil => intro k; simp [vector,length]
  | cons g r ih =>
    intro k
    have ha := short_addend hL g i k
    have hb := ih (Bridge.flip g i) k
    simp only [Pi.zero_apply,vector,length,Pi.add_apply] at *
    omega

end Dyson.Core.Reach
