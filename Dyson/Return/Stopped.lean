module
public import Dyson.Pool.Far
public import Dyson.Core.Islands.Minimum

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

theorem hop (c : Tick L) (x : Site L) : (steps x (Gas.swap c x):ℝ) ≤ strike c x := by
  by_cases hh : strike c x = 0
  · rw [fixed hh,Sweeps.steps_self,hh];simp
  apply le_trans _ (Alarm.strike_ge hh)
  have hn : steps x (Gas.swap c x) ≤ 1 := by
    cases c with
    | none => simp [Gas.swap]
    | some a =>
      by_cases he : a.1 = x ∨ tip a = x
      · rcases he with rfl|rfl
        · simpa only [Gas.swap,Equiv.swap_apply_left] using Sweeps.steps_tip a
        simpa only [Gas.swap,Equiv.swap_apply_right,steps_symm (tip a)] using Sweeps.steps_tip a
      exact False.elim (hh (by simp [strike_some,ends,Ledger.one,not_or.mp he]))
  exact_mod_cast hn

theorem travel_steps (r : Story L) (x : Site L) : (steps x (dest r x):ℝ) ≤ jumps x r := by
  induction r generalizing x with
  | nil => simp [dest]
  | cons c r ih =>
    rw [dest,Equiv.Perm.mul_apply,Cuts.jumps_cons]
    apply le_trans _ (add_le_add (hop c x) (ih (Gas.swap c x)))
    exact_mod_cast steps_triangle ..

def capped (d : ℕ) (i x : Site L) := min (d:ℝ) (steps i x:ℝ)

theorem capped_step (d : ℕ) (i : Site L) (c : Tick L) (x : Site L) :
    capped d i (Gas.swap c x) ≤ capped d i x + strike c x := by
  have hu : (steps i (Gas.swap c x):ℝ) ≤ steps i x + strike c x := by
    apply le_trans _ (add_le_add_right (hop c x) (steps i x:ℝ))
    exact_mod_cast steps_triangle ..
  unfold capped
  rw [← min_add_add_right]
  exact min_le_min (le_add_of_nonneg_right (strike_nn ..)) hu

theorem stopped (μ : Mesh L) (d : ℕ) (i : Site L) (B : Finset (Site L))
    (r : Story L) (x : Site L) :
    μ.run r.length (fun w => exp (capped d i (dest (update B r w) x))) ≤
      exp (capped d i x)*boost μ (ball i d) r x := by
  induction r generalizing B x with
  | nil => simp [Screen.update,dest,boost]
  | cons c r ih =>
    by_cases hx : x ∈ ball i d
    · rw [boost,ite_eq_left hx,List.length_cons,Mesh.front]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Speed.replaced μ B c (Speed.boost_nn μ (ball i d) r) x) (exp_pos _).le)
      rw [← Avg.scale]
      apply Avg.mono;intro e
      simp only [Screen.update,dest,Equiv.Perm.mul_apply]
      apply (ih (send B c) (Gas.swap (repl B c e) x)).trans
      rw [← mul_assoc,← exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (capped_step ..)) (Speed.boost_nn ..)
    rw [Speed.off _ _ hx,mul_one]
    have hl : d < steps i x := lt_of_not_ge fun h => hx ((within i x).mono h)
    apply Avg.le;intro w;rw [exp_le_exp,capped,capped,min_eq_left (Nat.cast_le.mpr hl.le)]
    exact min_le_left ..

theorem cropped (μ : Mesh L) (d : ℕ) (x : Site L) (B : Finset (Site L)) (r : Story L) :
    ∑ y, course μ B r x y * exp (capped d x y) ≤ boost μ (ball x d) r x := by
  rw [course_eval μ B r x (fun y => exp (capped d x y))]
  simpa [capped] using stopped μ d x B r x

end Dyson.Return
