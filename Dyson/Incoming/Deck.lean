module
public import Dyson.Incoming.Far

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

def localFee (s : ℝ) := allowance s*Patch.rawFee s + Patch.chargeFee s
theorem local_size : Size 0 localFee :=
  (allowance_size.prod Patch.raw_size).sum Patch.charge_size
theorem local_nn (s : ℝ) : 0 ≤ localFee s :=
  add_nonneg (mul_nonneg (allowance_nn _) (Patch.raw_nn _)) (Patch.charge_nn _)

theorem inside (h : Ordinary 10 T a₁ x₁) (hi : x₁ ∉ a₁.2) :
    ∑ y ∈ ball x₁ (radius T.s), reverseRow T a₁ x₁ y * |T.F a₁ y-smooth T a₁ x₁| ≤
      localFee T.s*budget 10 T (a₁,x₁) := by
  have hh := (common_range h).last (Near.self ..)
  rw [abs_sub_comm] at hh
  apply le_trans (sum_le_sum (s:=ball x₁ (radius T.s)) fun y _ =>
    mul_le_mul_of_nonneg_left (abs_sub_le (T.F a₁ y) (center T a₁ x₁) (smooth T a₁ x₁))
      (course_pos T.mesh a₁.2 a₁.1.reverse x₁ y))
  simp only [mul_add,sum_add_distrib]
  rw [← Finset.sum_mul,localFee,add_mul]
  apply add_le_add (near_sum h hi)
  apply le_trans _ hh
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => course_pos ..)).trans_eq
    (course_sum ..)

def error (T : World C) (u : Spot T) :=
  √(3*off T.s)*backAt T u + 3*off T.s*(Blur.fee T.s*guardAt T u)

theorem offset_good (h : Ordinary 10 T a₁ x₁) (hi : x₁ ∉ a₁.2) :
    |offset T a₁ x₁| ≤ localFee T.s*budget 10 T (a₁,x₁)+error T (a₁,x₁) := by
  rw [hole_offset h hi]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,reverseRow,abs_of_nonneg (course_pos ..)]
  rw [← Finset.sum_add_sum_compl (ball x₁ (radius T.s))]
  exact add_le_add (inside h hi) (far_sum h hi)

end Dyson.Incoming
