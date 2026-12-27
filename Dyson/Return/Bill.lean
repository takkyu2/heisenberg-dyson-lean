module
public import Dyson.Return.Coboundary

@[expose] public section
noncomputable section
namespace Dyson.Return
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp Dyson.Link
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open Dyson.Growth (radius factor Size Fast dust)
open Dyson.Ramp (width)
open Dyson.Link (span charge row)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open Dyson.Pool
open Dyson.Core.Sweeps (steps within steps_le steps_symm steps_triangle)
open Dyson.Speed (boost bound bound_nn)
open Dyson.Cuts (jumps strike_nn)
open Dyson.Core.Islands (bottom bottom_spec bottom_small refuge)
open Dyson.Core.Watch (readAt)
open Dyson.Grain (increment)
open Dyson.Cuts (cuts)
open Dyson.Flood (strike)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
attribute [local irreducible] Geometry.ball
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {e : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v E : Site L → ℝ} {z : ℝ} {α : Type}
variable {T : World C} {u : Spot T} {X Y Z : World C → ℝ}
variable {F G H : Local C} {P Q : Event C}
variable {u₀ v₀ : Geometry.Point} {D₀ : ℕ} {Z₀ : Finset (Site L)}
variable {a₀ : T.Law} {x₀ y₀ i₀ : T.Point} {l l' : Story T.L}

theorem step_near (c : Tick L) (x : Site L) : Near x (Gas.swap c x) 1 := by
  by_cases hh : strike c x = 0
  · rw [fixed hh];exact Near.self ..
  apply (within ..).mono
  cases c with
  | none => simp [Gas.swap]
  | some a =>
    by_cases he : a.1 = x ∨ tip a = x
    · rcases he with rfl|rfl
      · simpa only [Gas.swap,Equiv.swap_apply_left] using Sweeps.steps_tip a
      simpa only [Gas.swap,Equiv.swap_apply_right,steps_symm (tip a)] using Sweeps.steps_tip a
    exact False.elim (hh (by simp [strike_some,ends,Ledger.one,not_or.mp he]))

def feeBill (T : World C) (u : Spot T) :=
  1+2*depthFee T u+128*cap depthFee T u

theorem fee_stored : Stock (feeBill (C:=C)) :=
  ((Stock.const zero_le_one).add (stock_fee.scale (by norm_num : (0:ℝ) ≤ 2))).add
    (stock_fee.cap.scale (by norm_num : (0:ℝ) ≤ 128))

theorem change_bound (T : World C) (a : T.Law) (c : Tick T.L) (x : T.Point) :
    |changeAt (island T.g a) c x| ≤ strike c x * feeBill T (a,x) := by
  by_cases he : strike c x = 0
  · simp [changeAt,fixed he,Grain.increment,(inc_zero T.mesh.wide ..).mpr (fixed he),Grain.axial,he]
  have hh := cap_at (T:=T) stock_fee.nn (a:=a) (step_near c x)
  norm_num [massAt] at hh
  apply le_trans _ (le_mul_of_one_le_left (fee_stored.nn ..) (Alarm.strike_ge he))
  apply (abs_sub ..).trans
  apply (add_le_add (abs_add_le ..) (island_le T.control.base ..)).trans
  apply (add_le_add_left (add_le_add (Grain.increment_unit T.mesh.wide ..)
    (island_le T.control.base ..)) _).trans
  unfold feeBill depthFee at *
  linarith only [hh]

theorem repl_cost (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (x : Site L) :
    μ.atom (fun e => strike (repl B c e) x) ≤ 6*μ.d + strike c x := by
  rw [← Calm.count_strike μ x,← μ.atom.const (strike c x),← Avg.add]
  apply Avg.mono;intro e
  have hr : repl B c e = c ∨ repl B c e = e ∨ repl B c e = none := by
    rw [repl];split
    · cases e with
      | none => exact Or.inr (Or.inl rfl)
      | some a => rw [Screen.spare];split <;> simp
    exact Or.inl rfl
  rcases hr with hr|hr|hr <;> rw [hr]
  · exact le_add_of_nonneg_left (strike_nn ..)
  · exact le_add_of_nonneg_right (strike_nn ..)
  rw [strike_none];exact add_nonneg (strike_nn ..) (strike_nn ..)

theorem adjust_cost (T : World C) (a : T.Law) (c : Tick T.L) (x : T.Point)
    (B : Finset T.Point) :
    |adjust T.mesh B [c] (island T.g a) x| ≤ (6*T.mesh.d + strike c x)*feeBill T (a,x) := by
  rw [adjust_tick];split
  · rw [abs_zero];exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) T.mesh.hd.le)
      (strike_nn ..)) (fee_stored.nn ..)
  apply (Avg.abs_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (repl_cost T.mesh B c x) (fee_stored.nn ..))
  rw [← Avg.mul];exact Avg.mono _ fun _ => change_bound ..

theorem adjust_support (hs : Base s) (hw : Well g a)
    (hne : adjust g.p B [c] (island g a) x ≠ 0) :
    x ∉ B ∧ ∃ y, Post g a y ∧ Near x y 1 := by
  rw [adjust_tick] at hne
  split at hne
  · exact False.elim (hne rfl)
  refine ⟨by assumption,?_⟩
  by_contra! nh
  have hx : ¬ Post g a x := fun h => nh x h (Near.self ..)
  have hz (e : Tick L) : changeAt (island g a) (repl B c e) x = 0 :=
    island_tick hs hw hx _ fun h => nh _ h (step_near ..)
  simp only [hz,Avg.const,ne_eq,not_true_eq_false] at hne

end Dyson.Return
