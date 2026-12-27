module
public import Dyson.Return.Total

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

def backAt (T : World C) (u : Spot T) := √(backward T u)

theorem back_stock :
    Rate 0 (fun T : World C => T.mean fun u => backAt T u^2) := by
  apply back_rate.congr;intro T;congr 1;funext u
  exact (sq_sqrt (row_nn ..)).symm

theorem center_bound (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L)
    (f : Site L → ℝ) :
    |(course μ B r *ᵥ f) x - f x| ≤ √(row μ B r f x) := by
  rw [abs_sub_comm,mulVec,dotProduct,course_eval,row_eq]
  apply le_sqrt_of_sq_le;rw [sq_abs]
  simpa only [Avg.sub,Avg.const] using
    (μ.run r.length).square (fun w => f x - f (dest (Screen.update B r w) x))

theorem center_eq (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L)
    (f : Site L → ℝ) :
    (course μ B r *ᵥ f) x - f x = ∑ y, course μ B r x y*(f y-f x) := by
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,course_sum,one_mul]
  rfl

def liftFee (T : World C) (u : Spot T) := 8*travelCost 15 (reverseSpeed T u)

theorem lift_stored : Stock (liftFee (C:=C)) :=
  (stock_flight stock_reverse _).scale (by norm_num)

theorem raised_diff (T : World C) (a : T.Law) (x : T.Point) :
    |(course T.mesh a.2 a.1.reverse *ᵥ (fun y => raised T (a,y))) x - raised T (a,x)| ≤
    liftFee T (a,x)*guardAt T (a,x) := by
  rw [center_eq _ _ _ _ (fun y => raised T (a,y))]
  apply (abs_sum_le_sum_abs ..).trans
  have hg := guard_nn T (a,x)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (flight T.mesh a.2 a.1.reverse x 15) (by norm_num : (0:ℝ) ≤ 8)) hg)
  rw [Finset.mul_sum,Finset.sum_mul];apply sum_le_sum;intro y _
  rw [abs_mul,abs_of_nonneg (course_pos ..),abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left guard_all (course_pos ..)).trans_eq
  ring

theorem diff_bound (T : World C) (a : T.Law) (x : T.Point) :
    |(course T.mesh a.2 a.1.reverse *ᵥ difference T a) x - difference T a x| ≤
    backAt T (a,x)+liftFee T (a,x)*guardAt T (a,x) := by
  have hh : difference T a = T.F a - (fun y => raised T (a,y)) := rfl
  rw [hh,mulVec_sub,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (center_bound ..) (raised_diff ..))

end Dyson.Return
