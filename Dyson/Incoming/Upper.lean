module
public import Dyson.Incoming.Comparison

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

def allowance (s : ℝ) := Land.price (Growth.factor s) + 2*off s*Patch.volume s

theorem allowance_size : Size 0 allowance :=
  factor_size.base.sum (((off_fast.const 2).mul (span_size.pow 3)) 0)
theorem allowance_nn (s : ℝ) : 0 ≤ allowance s := by
  have := Land.price_pos (factor_nn s);have := off_pos s;have := Patch.vol_pos s
  unfold allowance;positivity

theorem course_bound (h : Ordinary k T a₁ x₁) (hi : x₁ ∉ a₁.2) (y : T.Point) :
    course T.mesh a₁.2 a₁.1.reverse x₁ y ≤ allowance T.s / Patch.volume T.s := by
  have hp := h.under.reverse.full
  have hd : duration T.mesh a₁.1.reverse = T.s := by
    rw [duration,List.length_reverse,h.valid.1];exact T.g.length
  have ht := hp.group.reg.upper (show x₁ ∉ patch T.s x₁ a₁.2 from
    fun hh => hi (hp.sub hh)) y
  rw [hd] at ht
  apply (lost hp hi y).trans
  rw [allowance,add_div,mul_div_cancel_right₀ _ (Patch.vol_pos _).ne']
  apply add_le_add _ le_rfl
  apply ht.trans
  rw [Land.shape,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_left (Land.price_pos (factor_nn _)).le (Patch.vol_pos _)
  unfold Patch.volume;gcongr
  linarith [T.control.upper,Nat.cast_nonneg (α:=ℝ) (span T.s)]

theorem returns (hv : Valid g a) : travel a.2 a.1.reverse = a.2 := by
  have ht := Rotation.travel_back a.2 a.1;rw [hv.2.1] at ht;exact ht

end Dyson.Incoming
