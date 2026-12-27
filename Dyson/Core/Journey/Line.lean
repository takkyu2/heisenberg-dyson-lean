module
public import Dyson.Core.Islands.Decompose

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}

def base (t : Fin 3) (v w : Point) := if v t ≤ w t then v else w

def mark (t : Fin 3) (V : Point → ℝ) (v w : Point) := ((w t:ℝ)-v t) * V (base t v w)

@[simp] theorem mark_self (t : Fin 3) (V : Point → ℝ) (v : Point) : mark t V v v = 0 :=
  by simp [mark]

def line (t : Fin 3) (V : Point → ℝ) : Point → Strip L → Site L → ℝ
  | _,[],_ => 0
  | v,g::l,i =>
    mark t V v (v+addend g i) + line t V (v+addend g i) l (Bridge.flip g i)

def unit (w : Point) := fun v => if w=v then (1:ℝ) else 0

theorem line_one (t : Fin 3) (l : Strip L) (i : Site L) (v : Point) :
    line t (fun _ => 1) v l i = (vector l i t:ℝ) := by
  induction l generalizing v i with
  | nil => simp [line,vector]
  | cons g l ih => simp [line,vector,mark,ih]

theorem mark_bound (hL : 3 ≤ L) (t : Fin 3) (w v : Point) (g : Edge L × Bool) (i : Site L) :
    |mark t (unit w) v (v+addend g i)| ≤ Reach.count g i := by
  have ht := short_addend hL g i t
  simp only [Pi.zero_apply] at ht
  have hh : |(addend g i t:ℝ)| ≤ Reach.count g i := by
    exact_mod_cast (show |addend g i t| ≤ (Reach.count g i:ℤ) by rw [abs_le];omega)
  simp only [mark,Pi.add_apply,Int.cast_add,add_sub_cancel_left,unit]
  split <;> simp [hh]

theorem line_bound (hL : 3 ≤ L) (t : Fin 3) (w v : Point) (l : Strip L) (i : Site L) :
    |line t (unit w) v l i| ≤ Reach.length l i := by
  induction l generalizing v i with
  | nil => simp [line,Reach.length]
  | cons g l ih =>
    rw [line,Reach.length,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (mark_bound hL _ _ _ _ _) (ih ..))

theorem line_sum (hL : 3 ≤ L) (hv : near 0 v d) (hr : d+Reach.length l i ≤ r)
    (t : Fin 3) (V : Point → ℝ) :
    line t V v l i = ∑ w ∈ cube 0 r, V w * line t (unit w) v l i := by
  induction l generalizing v i d with
  | nil => simp [line]
  | cons g l ih =>
    rw [Reach.length,← add_assoc] at hr
    have hw := shift_in hv (short_addend hL g i)
    have hb : base t v (v+addend g i) ∈ cube 0 r := by
      apply mem_cube.mpr;unfold base;split
      · exact hv.mono (by omega)
      exact hw.mono (by omega)
    simp only [line,mul_add,Finset.sum_add_distrib,ih hw hr]
    congr 1
    simp only [mark,unit,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',hb,ite_true]
    exact mul_comm _ _

theorem line_support (hL : 3 ≤ L) (hv : near 0 v d)
    (h : line t (unit w) v l i ≠ 0) : near 0 w (d+Reach.length l i) := by
  by_contra hn
  rw [line_sum hL hv le_rfl] at h
  apply h
  exact sum_eq_zero fun j hj => by
    have he : w ≠ j := fun he => hn (he.symm ▸ mem_cube.mp hj)
    simp [unit,he]

end Dyson.Core.Journey
