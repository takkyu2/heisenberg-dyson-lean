module
public import Dyson.Flow.Marks

@[expose] public section
noncomputable section
namespace Dyson.Flow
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

def totalAt (T : World C) (u : Spot T) :=
  |wind T.mesh u.1.2 u.1.1 u.2| + count T.mesh u.1.2 u.1.1 u.2*(span T.s:ℝ)⁻¹ +
    latter T.mesh u.1.2 u.1.1 u.2*((span T.s:ℝ)⁻¹)^2

theorem total_nn (T : World C) (u : Spot T) : 0 ≤ totalAt T u :=
  add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (count_nn ..) (by positivity)))
    (mul_nonneg (latter_nn ..) (sq_nonneg _))

def totalFee (s : ℝ) :=
  windCost s + Growth.factor s*(1+s)*(span s:ℝ)⁻¹ + s*windCost s*((span s:ℝ)⁻¹)^2

theorem totalFee_nn (hs : 0 ≤ s) : 0 ≤ totalFee s := by
  have := factor_nn s;have := windCost_nn s;unfold totalFee;positivity

theorem total_size : Size (1/2) totalFee := by
  have h := ((Size.const 1).weaken (by norm_num : (0:ℝ) ≤ 1)).sum Size.id
  exact (wind_size.sum (((factor_size.mul h).mul span_inv).weaken (by norm_num))).sum
    (((Size.id.mul wind_size).mul (span_inv.pow 2)).weaken (by norm_num))

theorem sum_total (h : Ordinary k T a₁ x₁) :
    ∑ y ∈ ball x₁ (span T.s), totalAt T (a₁,y) ≤ totalFee T.s := by
  have hh := h.under
  have hn : span T.s ≤ radius T.s := by have := T.control.room;omega
  simp only [totalAt,sum_add_distrib,← Finset.sum_mul]
  exact add_le_add (add_le_add (sum_wind hh.full hn)
    (mul_le_mul_of_nonneg_right (count_sum hh hn) (by positivity)))
    (mul_le_mul_of_nonneg_right (norm_latter hh hn) (sq_nonneg _))

theorem latter_le (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    latter μ B r x ≤ duration μ r*bound μ r x := by
  unfold duration
  rw [mul_assoc,← Return.constant]
  apply Cuts.mono;intro l c w he
  exact mul_le_mul_of_nonneg_left ((Speed.wind_bound ..).trans
    (show bound μ w x ≤ bound μ r x by
      rw [he];simpa using Speed.right μ (l++[c]) w x)) μ.nn

def totalCap (T : World C) (u : Spot T) :=
  speed T u + (6*T.s+Return.hits T u) + T.s*speed T u

theorem cap_stock : Stock (totalCap (C:=C)) :=
  (stock_speed.add ((Stock.time.scale (by norm_num : (0:ℝ) ≤ 6)).add stock_hits)).add
    (Stock.time.mul stock_speed)

theorem total_cap (hv : Valid T.g a₁) (x : T.Point) :
    totalAt T (a₁,x) ≤ totalCap T (a₁,x) := by
  have ht : duration T.mesh a₁.1 = T.s := by rw [duration,hv.1];exact T.g.length
  have hs : (span T.s:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast NeZero.pos (span T.s))
  apply add_le_add (add_le_add (Speed.wind_bound ..) _) _
  · exact (mul_le_of_le_one_right (count_nn ..) hs).trans
      ((count_le ..).trans_eq (by rw [ht];rfl))
  exact (mul_le_of_le_one_right (latter_nn ..)
    (pow_le_one₀ (by positivity) hs)).trans ((latter_le ..).trans_eq (by rw [ht];rfl))

end Dyson.Flow
