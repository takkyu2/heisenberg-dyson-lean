module
public import Dyson.Return.Stopped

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

def distPower (x y : Site L) (n : ℕ) := (1+(steps x y:ℝ))^n

def travelCost (k : ℕ) (t : ℝ) := (2:ℝ)^k * (1+((2*t)^k+(2*(k:ℝ))^k))

theorem dist_nn (x y : Site L) (n : ℕ) : 0 ≤ distPower x y n := by
  unfold distPower;positivity

theorem flight (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) (k : ℕ) :
    ∑ y, course μ B r x y * distPower x y k ≤ travelCost k (bound μ r x) := by
  rw [course_eval μ B r x (fun y => distPower x y k)]
  unfold travelCost
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add_right (Speed.moments μ B r x k) 1) (by positivity))
  rw [← (μ.run r.length).const 1,← Avg.add,← Avg.scale]
  apply Avg.mono;intro w
  unfold distPower
  apply (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (travel_steps (update B r w) x) 1) k).trans
  simpa only [one_pow] using pow_plus zero_le_one (Cuts.jumps_nn x (update B r w)) k

theorem travelCost_nn (k : ℕ) (ht : 0 ≤ t) : 0 ≤ travelCost k t := by
  unfold travelCost;positivity

theorem travelCost_mono (k : ℕ) (ht : 0 ≤ t) (he : t ≤ p) :
    travelCost k t ≤ travelCost k p := by unfold travelCost;gcongr

theorem stock_flight (hf : Stock F) (k : ℕ) :
    Stock (fun T u => travelCost k (F T u)) :=
  ((Stock.const zero_le_one).add (((hf.scale (by norm_num : (0:ℝ) ≤ 2)).pow k).add
    (Stock.const (by positivity : 0 ≤ (2*(k:ℝ))^k)))).scale (by positivity)

theorem toll_dist (x y : Site L) : toll (steps x y) ≤ 8*distPower x y 15 := by
  have h : Geometry.vol (steps x y) ≤ (2*(1+(steps x y:ℝ)))^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith : 2*(steps x y:ℝ)+1 ≤ 2*(1+steps x y)) _
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq
  unfold massAt distPower;ring

theorem guard_all {x y : T.Point} {a : T.Law} :
    |raised T (a,x)-raised T (a,y)| ≤ 8*distPower x y 15 * guardAt T (a,x) :=
  (guard_far (T:=T) (a:=a) (within x y)).trans
    (mul_le_mul_of_nonneg_right (toll_dist x y) (guard_nn ..))

end Dyson.Return
