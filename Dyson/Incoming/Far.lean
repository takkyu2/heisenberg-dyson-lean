module
public import Dyson.Incoming.Near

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

theorem restricted_row (μ : Mesh L) (B : Finset (Site L)) (r : Story L)
    (f : Site L → ℝ) (S : Finset (Site L)) (x : Site L)
    (hp : ∑ y ∈ S, course μ B r x y ≤ p) :
    ∑ y ∈ S, course μ B r x y * |f y-f x| ≤ √p * √(row μ B r f x) := by
  have ht := sum_mul_le_sqrt_mul_sqrt S (fun y => √(course μ B r x y))
    (fun y => √(course μ B r x y)*|f y-f x|)
  simp only [← mul_assoc,Real.mul_self_sqrt (course_pos ..),mul_pow,sq_sqrt (course_pos ..),
    sq_abs,sub_sq_comm _ (f x)] at ht
  apply ht.trans
  exact mul_le_mul (sqrt_le_sqrt hp) (sqrt_le_sqrt
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ =>
      mul_nonneg (course_pos ..) (sq_nonneg _))) (sqrt_nonneg _) (sqrt_nonneg _)

theorem far_sum (h : Ordinary k T a₁ x₁) (hi : x₁ ∉ a₁.2) :
    ∑ y ∈ out T.s x₁, reverseRow T a₁ x₁ y * |T.F a₁ y-smooth T a₁ x₁| ≤
      √(3*off T.s)*backAt T (a₁,x₁) +
      3*off T.s*(Blur.fee T.s * guardAt T (a₁,x₁)) := by
  have he : raised T (a₁,x₁) = T.F a₁ x₁ := ext_eq h.post (Near.self ..) hi _
  have hh := (all_range T a₁ x₁).last (Near.self ..)
  rw [he,abs_sub_comm] at hh
  have ht := outside h.under.reverse.full hi
  apply le_trans (sum_le_sum (s:=out T.s x₁) fun y _ =>
    mul_le_mul_of_nonneg_left (abs_sub_le (T.F a₁ y) (T.F a₁ x₁) (smooth T a₁ x₁))
      (course_pos T.mesh a₁.2 a₁.1.reverse x₁ y))
  simp only [mul_add,sum_add_distrib]
  rw [← Finset.sum_mul]
  exact add_le_add (restricted_row _ _ _ _ _ _ ht) (mul_le_mul ht hh (abs_nonneg _)
    (mul_nonneg (by norm_num) (off_pos _).le))

end Dyson.Incoming
