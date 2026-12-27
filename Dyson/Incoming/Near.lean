module
public import Dyson.Incoming.Upper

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

def reverseRow (T : World C) (a : T.Law) := course T.mesh a.2 a.1.reverse

def offset (T : World C) (a : T.Law) (x : T.Point) :=
  (reverseRow T a *ᵥ T.F a) x - T.F a x + (raised T (a,x) - smooth T a x)

theorem hole_offset (h : Ordinary k T a₁ x₁) (hi : x₁ ∉ a₁.2) :
    offset T a₁ x₁ = ∑ y, reverseRow T a₁ x₁ y * (T.F a₁ y-smooth T a₁ x₁) := by
  have he : raised T (a₁,x₁) = T.F a₁ x₁ := ext_eq h.post (Near.self ..) hi _
  simp only [offset,he,reverseRow,mul_sub,sum_sub_distrib,← Finset.sum_mul,
    course_sum,one_mul,mulVec,dotProduct];ring

theorem offset_any (T : World C) (a : T.Law) (x : T.Point) :
    |offset T a x| ≤ backAt T (a,x) + Blur.fee T.s * guardAt T (a,x) := by
  apply (abs_add_le ..).trans;rw [abs_sub_comm (raised T (a,x))]
  exact add_le_add (center_bound ..) ((all_range T a x).last (Near.self ..))

theorem near_sum (h : Ordinary 10 T a₁ x₁) (hi : x₁ ∉ a₁.2) :
    ∑ y ∈ ball x₁ (radius T.s), reverseRow T a₁ x₁ y * |T.F a₁ y-center T a₁ x₁| ≤
    allowance T.s*Patch.rawFee T.s*budget 10 T (a₁,x₁) := by
  let A := ball x₁ (9*radius T.s)
  let f := fun y => reverseRow T a₁ x₁ y*|T.F a₁ y-center T a₁ x₁|
  have he : ∑ y ∈ A, f y = ∑ y ∈ A \ a₁.2, f y := by
    have ht : ∀ y ∈ A, y ∉ A \ a₁.2 → f y = 0 := by
      intro y hy hn
      have hb : y ∈ a₁.2 := by simpa [mem_sdiff,hy] using hn
      have hz := exits T.mesh a₁.1.reverse hi (show y ∈ travel a₁.2 a₁.1.reverse by
        rwa [returns h.valid])
      unfold f reverseRow;rw [hz,zero_mul]
    exact (sum_subset sdiff_subset ht).symm
  apply le_trans (b:=∑ y ∈ A, f y) (sum_le_sum_of_subset_of_nonneg
    (ball_mono x₁ (by omega)) (fun _ _ _ => mul_nonneg (course_pos ..) (abs_nonneg _)))
  rw [he]
  have hq := mul_le_mul_of_nonneg_left (Patch.holes_total h)
    (div_nonneg (allowance_nn T.s) (Patch.vol_pos T.s).le)
  apply le_trans _ (hq.trans_eq ?_)
  · rw [Finset.mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (course_bound h hi y) (abs_nonneg _)
  have hp := (Patch.vol_pos T.s).ne'
  field_simp

end Dyson.Incoming
