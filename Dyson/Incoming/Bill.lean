module
public import Dyson.Incoming.Deck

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

def extra (T : World C) (u : Spot T) :=
  Ledger.one (¬Ordinary 20 T u.1 u.2) *
    (backAt T u+Blur.fee T.s*guardAt T u)

theorem extra_nn (T : World C) (u : Spot T) : 0 ≤ extra T u :=
  mul_nonneg (one_nn _) (add_nonneg (sqrt_nonneg _) (mul_nonneg (Blur.fee_nn _) (guard_nn ..)))

theorem error_nn (T : World C) (u : Spot T) : 0 ≤ error T u :=
  add_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (off_pos _).le)
      (mul_nonneg (Blur.fee_nn _) (guard_nn ..)))

theorem stock_fee : Stock (fun (T : World C) _ => Blur.fee T.s) :=
  Stock.uniform (Pool.Poly.of_size Blur.fee_size) (fun T => Blur.fee_nn T.s)

theorem small_extra : Small (fun (T : World C) u => extra T u*speed T u) := by
  have h₁ := small_pair ((Patch.rare_ordinary (C:=C) 20).mom stock_speed 2 (by decide))
    back_stock.poly
  have h₂ := guard_rare (Patch.rare_ordinary (C:=C) 20) (stock_fee.mul stock_speed)
  apply (h₁.add h₂).dom
  intro T u;rw [abs_of_nonneg (mul_nonneg (extra_nn ..) (stock_speed.nn ..))]
  unfold extra;exact le_of_eq (by ring)

theorem small_error : Small (fun (T : World C) u => error T u * speed T u) := by
  have hx := Swift.of_fast (C:=C) (off_fast.const 3)
  have h₁ : Swift (fun T : World C => T.mean (fun u => (√(3*off T.s) * speed T u)^2)) := by
    simp only [mul_pow,sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (off_pos _).le),Avg.scale]
    exact hx.mul (stock_speed.moment 2)
  have h₂ := guard_swift (stock_fee.mul stock_speed) hx
  apply ((small_pair h₁ back_stock.poly).add h₂).dom
  intro T u;rw [abs_of_nonneg (mul_nonneg (error_nn ..) (stock_speed.nn ..))]
  unfold error;exact le_of_eq (by ring)

def overhead (T : World C) (u : Spot T) := extra T u*speed T u+error T u*speed T u

theorem overhead_nn (T : World C) (u : Spot T) : 0 ≤ overhead T u :=
  add_nonneg (mul_nonneg (extra_nn ..) (stock_speed.nn ..))
    (mul_nonneg (error_nn ..) (stock_speed.nn ..))

theorem overhead_small : Small (overhead (C:=C)) := small_extra.add small_error

end Dyson.Incoming
