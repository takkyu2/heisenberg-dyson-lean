module
public import Dyson.Flow.Decay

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

def windCost (s : ℝ) := Geometry.vol (radius s)*(2*tiny s) +
    influence s*(8*(1+(radius s:ℝ)) + Growth.factor s*(81*radius s))
theorem windCost_nn (s : ℝ) : 0 ≤ windCost s := by
  have := tiny_nn s;have := influence_nn s;have := factor_nn s
  unfold windCost Geometry.vol;positivity

theorem wind_size : Size (1/2) windCost := by
  have h₁ := (vol_size (by norm_num) radius_size).mul_fast (small.const 2)
  have h₂ := ((Size.const 1).weaken (by norm_num : (0:ℝ) ≤ 1/2)).sum radius_size
  have h₃ := (Size.const 81).mul radius_size
  have h₄ := ((Size.const 8).mul h₂).add (factor_size.mul h₃)
  exact (h₁ _).sum ((Census.influence_size.mul h₄).weaken (by norm_num))

theorem sum_wind (h : Piece μ s r B Z i) (hn : n ≤ radius s) :
    ∑ x ∈ ball i n, |wind μ B r x| ≤ windCost s := by
  apply le_trans (sum_le_sum (s:=ball i n) fun x hx =>
    ordinate h ((mem_ball.mp hx).mono (by omega)) le_rfl)
  rw [sum_add_distrib,← Finset.mul_sum _ _ (influence s),sum_const,nsmul_eq_mul]
  have he : ((ball i n).card:ℝ) ≤ Geometry.vol (radius s) :=
    (Nat.cast_le.mpr (card_le_card (ball_mono _ hn))).trans (card_ball ..)
  exact add_le_add (mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (tiny_nn s)))
    (mul_le_mul_of_nonneg_left (sum_profile h.group.few hn _) (influence_nn _))

theorem sum_suffix (h : Under μ s r B i) (he : r = l₁++l₂) (hn : n ≤ radius s) :
    ∑ x ∈ ball i n, |wind μ (travel B l₁) l₂ x| ≤ windCost s :=
  sum_wind (h.piece (u:=l₁) (w:=l₂) (v:=[]) (by simpa using he)) hn

def latter (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :=
  cuts r fun l c w => μ.d * |wind μ (send (travel B l) c) w x|

theorem latter_nn (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    0 ≤ latter μ B r x := Cuts.nonneg fun _ _ _ _ => mul_nonneg μ.nn (abs_nonneg _)

theorem norm_latter (h : Under μ s r B i) (hn : n ≤ radius s) :
    ∑ x ∈ ball i n, latter μ B r x ≤ s*windCost s := by
  unfold latter
  rw [← Cuts.sum_over r _ (fun x l c w => μ.d*|wind μ (send (travel B l) c) w x|)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.dur (windCost_nn _))
  unfold Land.duration
  rw [mul_assoc,← Return.constant]
  apply Cuts.mono;intro l c w he
  rw [← Finset.mul_sum]
  have ht := sum_suffix h (l₁:=l++[c]) (l₂:=w) (by simpa using he) hn
  rw [travel_join,travel_front,travel_nil] at ht
  exact mul_le_mul_of_nonneg_left ht μ.nn

end Dyson.Flow
