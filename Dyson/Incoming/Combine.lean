module
public import Dyson.Incoming.Bill

@[expose] public section
noncomputable section
namespace Dyson.Incoming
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
open Dyson.Return (backAt back_stock center_bound guard_all)
open Dyson.Census (Shield Under)
open Dyson.Growth (radius_size factor_size factor_nn)
open Dyson.Link (fill ext_post)
open Dyson.Patch (Ordinary budget budget_nn budget_rate)
open Dyson.Census (Piece patch influence influence_nn tiny_nn effect)
open Dyson.Growth (tiny small)
open Dyson.Return (hits stock_hits)
open Dyson.Land (duration duration_nn)
open Dyson.Flow (share totalAt share_rate share_nn)
open Dyson.Blur (smooth common common_range all_range)
open Dyson.Growth (gauge dust_fast)
open Dyson.Patch (center)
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
variable {a₁ : T.Law} {i₁ j₁ x₁ y₁ z₁ : T.Point}
variable {l₁ l₂ l₃ : Story L} {Z : Finset (Site L)}
variable {v₁ w₁ : Story L}

def dev (T : World C) (u : Spot T) := offset T u.1 u.2 * wind T.mesh u.1.2 u.1.1 u.2

theorem dev_le (T : World C) (u : Spot T) :
    |dev T u| ≤ localFee T.s * share T u + overhead T u := by
  obtain ⟨a,x⟩ := u
  have hn := mul_nonneg (local_nn T.s) (share_nn T (a,x))
  have hh := Speed.wind_bound T.mesh a.2 a.1 x
  by_cases hv : Ordinary 20 T a x
  · by_cases hi : x ∈ a.2
    · rw [dev,Drag.blocked _ hi,mul_zero,abs_zero]
      exact add_nonneg hn (overhead_nn ..)
    rw [dev,abs_mul]
    apply (mul_le_mul_of_nonneg_right (offset_good (hv.sub (by decide : 10 ≤ 20)) hi)
      (abs_nonneg _)).trans
    rw [add_mul]
    apply add_le_add
    · have he : |wind T.mesh a.2 a.1 x| ≤ totalAt T (a,x) :=
        (le_add_of_nonneg_right (mul_nonneg (Flow.count_nn ..) (by positivity))).trans
        (le_add_of_nonneg_right (mul_nonneg (Flow.latter_nn ..) (sq_nonneg _)))
      rw [share,ite_eq_left hv,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (budget_nn ..)) (local_nn _)
    exact le_add_of_nonneg_of_le (mul_nonneg (extra_nn ..) (stock_speed.nn ..))
      (mul_le_mul_of_nonneg_left hh (error_nn ..))
  apply le_add_of_nonneg_of_le hn
  apply le_add_of_le_of_nonneg _ (mul_nonneg (error_nn ..) (stock_speed.nn ..))
  rw [dev,abs_mul,extra,Ledger.one,ite_eq_left hv,one_mul]
  exact mul_le_mul (offset_any T a x) hh (abs_nonneg _)
    (add_nonneg (sqrt_nonneg _) (mul_nonneg (Blur.fee_nn _) (guard_nn ..)))

theorem dev_rate : Rate (-1) (fun T : World C => T.mean (dev T)) := by
  have hh : Rate (-1) (fun T : World C => localFee T.s*T.mean (share T)) :=
    ((Rate.of_size local_size).mul share_rate).weaken (by norm_num)
  apply (hh.sum (overhead_small.value _)).le
  intro T;rw [← Avg.scale,← Avg.add]
  exact (Avg.abs_le ..).trans (Avg.mono _ (dev_le T))

end Dyson.Incoming
