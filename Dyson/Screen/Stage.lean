module
public import Dyson.Screen.Telescope

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

structure Stage (L : ℕ) [NeZero L] where
  p : Mesh L
  S : Finset (Site L)
  u : Story L
  v : Story L
  e : Finset (Edge L)

namespace Stage
variable (a : Stage L)

def time := effort a.p a.u + effort a.p a.v
def path := outline a.S a.u a.v
def frame := scene a.p a.S a.u a.v a.e

theorem nn : 0 ≤ a.time := add_nonneg (effort_nn ..) (effort_nn ..)
theorem path_le : effort a.p a.path ≤ a.time + 1 := by
  have hh : ∀ r : Story L, ∀ B, (record B r).length = r.length := by
    intro r
    induction r with
    | nil => intro B;rfl
    | cons c r ih => intro B;rw [record,List.length_cons,ih];rfl
  rw [path,outline,effort,hh,List.length_append,List.length_cons,time,effort,effort]
  push_cast
  have hb := hits_record a.S (a.u++none::a.v)
  rw [hits_join,hits,bill] at hb
  linarith [a.p.dt]

theorem time_le (u : α → Stage L) {T : α → ℝ} (h : ∀ a, (u a).time ≤ |T a|) :
    ∀ a, effort (u a).p (u a).path ≤ |T a|+1 := fun a =>
  (path_le _).trans (by gcongr;exact h a)

theorem frame_bound (u : α → Stage L) {T : α → ℝ} (h : ∀ a, (u a).time ≤ |T a|)
    (i j : Ext (Site L)) : Modest T (fun a => (u a).frame i j) := by
  unfold frame scene insertAt
  apply Modest.spliceAt
  · apply hit_raw (p:=fun a => (u a).p)
    exact fun a => (le_add_of_nonneg_right (effort_nn ..)).trans (h a)
  apply Modest.spliceAt
  · intro i j
    exact Modest.finite (fun b : Finset (Site L) × Finset (Edge L) => bump b.1 b.2 i j)
      (fun a => (travel (u a).S (u a).u,(u a).e))
  apply Modest.sheetAt
  exact fun a => (le_add_of_nonneg_left (effort_nn ..)).trans (h a)

end Stage

variable {f : Mesh L → Finset (Site L) → Story L → Aug (Site L) → ℝ}

def Admissible (f : Mesh L → Finset (Site L) → Story L → Aug (Site L) → ℝ) :=
  (∀ p S r, Test (f p S r)) ∧
    Modest Stage.time (fun a : Stage L => f a.p a.S a.path a.frame)

theorem Admissible.uniform (hf : Admissible f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p B, Accepted p B (f p B) K := by
  obtain ⟨K,hK,h⟩ := hf.2
  refine ⟨K,hK,fun p S => ⟨hK,hf.1 p S,fun u v e => ?_⟩⟩
  have hh := h ⟨p,S,u,v,e⟩
  rw [abs_of_nonneg (Stage.nn _),Stage.time,← add_assoc] at hh
  exact hh

def Correction (f : Mesh L → Finset (Site L) → Story L → Aug (Site L) → ℝ)
    (μ : Mesh L) (B : Finset (Site L)) (n : ℕ) :=
  μ.run n (fun r => f μ B (record B r) (raw (roll r) B)) -
    μ.run n (fun r => f μ B (record B r) (sheet μ B r))

theorem Admissible.vanish (hf : Admissible f) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Mesh L) (B) (n : ℕ), n*p.d = s →
      |Correction f p B n| ≤ C*p.d := by
  obtain ⟨K,hK,h⟩ := hf.uniform
  refine ⟨|s*price L K s|,abs_nonneg _,fun p S n hs =>
    ((h p S).total hs.le).trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) p.nn)
  rw [← hs];ring_nf;exact le_rfl

end Dyson.Screen
