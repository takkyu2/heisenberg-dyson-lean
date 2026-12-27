module
public import Dyson.Core.FieldLaw.Scale

@[expose] public section
noncomputable section
namespace Dyson.Core.Ergodic
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {Y : Type} [Fintype Y]
variable {X : Type} [Fintype X] {p : X × Y → Site L} {A B d N : ℕ}

def flip (b : Bool) : ℝ := if b then 1 else -1

theorem flip_abs (b : Bool) : |flip b| ≤ 1 := by cases b <;> simp [flip]

def group (p : X × Y → Site L) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ)
    (a : ℝ) (x : X) (u : Scenario L k) := ∑ y, (sight w G (p (x,y)) u - a)

def score (p : X × Y → Site L) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ)
    (a : ℝ) (u : Scenario L k) := ∑ x, |group p w G a x u|

def viewer (p : X × Y → Site L) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ)
    (b : X → Bool) (i : X × Y) (u : Scenario L k) := flip (b i.1) * sight w G (p i) u

theorem sign_identity (hs : 0 ≤ s) (h : ℝ) (p : X × Y → Site L) (w : ι → Point × Fin 3)
    (G : Signals k ι → ℝ) (u : Scenario L k) (b : X → Bool) :
    totalView (viewer p w G b) u - observe s h (totalView (viewer p w G b)) =
      ∑ x, flip (b x)*group p w G (expectationAt L s h w G) x u := by
  unfold totalView viewer
  rw [observe_sum,← sum_sub_distrib,Fintype.sum_prod_type]
  simp only [group,E_scale,sight_eq hs,Finset.mul_sum,mul_sub]

theorem select (p : X × Y → Site L) (w : ι → Point × Fin 3) (G : Signals k ι → ℝ)
    (a : ℝ) (u : Scenario L k) :
    ∃ b : X → Bool, score p w G a u = ∑ x, flip (b x)*group p w G a x u := by
  refine ⟨fun x => decide (0 ≤ group p w G a x u),sum_congr rfl fun x _ => ?_⟩
  by_cases h : 0 ≤ group p w G a x u
  · simp [flip,h,abs_of_nonneg h]
  simp [flip,h,abs_of_neg (not_le.mp h)]

theorem sign_bound (hs : 0 ≤ s) (h ε : ℝ) (p : X × Y → Site L)
    (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) (u : Scenario L k) :
    alert (score p w G (expectationAt L s h w G)) (ε*Fintype.card (X × Y)) u ≤
      ∑ b, deviation (viewer p w G b) ε (observe s h (totalView (viewer p w G b))) u := by
  obtain ⟨b,hb⟩ := select p w G (expectationAt L s h w G) u
  apply le_trans _ (single_le_sum (f:=fun b =>
    deviation (viewer p w G b) ε (observe s h (totalView (viewer p w G b))) u)
    (fun _ _ => by unfold deviation;split <;> simp) (mem_univ b))
  rw [alert,deviation,sign_identity hs,← hb]
  split_ifs <;> norm_num
  grind

theorem score_bound (p : X × Y → Site L) (w : ι → Point × Fin 3)
    (hG : ∀ u, |G u| ≤ 1) (ha : |a| ≤ 1) (u : Scenario L k) :
    score p w G a u ≤ 2*Fintype.card (X × Y) := by
  calc
    _ ≤ ∑ _x : X, ∑ _y : Y, (2:ℝ) := by
      apply sum_le_sum
      intro x _
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun y _ => ?_
      exact (abs_sub _ _).trans ((add_le_add (hG _) ha).trans_eq (by norm_num))
    _ = _ := by simp [Fintype.card_prod];ring

end Dyson.Core.Ergodic
