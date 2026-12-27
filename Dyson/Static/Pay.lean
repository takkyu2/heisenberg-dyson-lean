module
public import Dyson.Static.Sum

@[expose] public section
noncomputable section
namespace Dyson.Static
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
open Dyson.Blur (grad smooth)
open Dyson.Core.Shelter (net free)
open Dyson.Contact (stream tape)
open Dyson.Flow (share share_rate share_nn incidence count latter totalAt)
open Dyson.Core.Ledger (one_nn)
open Dyson.Land (duration)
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
variable {d₁ d₂ : Fin 3} {l₄ : Story T.L} {U : Site L → ℝ} {A : Edge L → ℝ}

def levelAt (T : World C) (u : Spot T) :=
  if Ordinary 20 T u.1 u.2 then Blur.common T u else Blur.fee T.s * guardAt T u

def ceilingAt (T : World C) (u : Spot T) :=
  if Ordinary 20 T u.1 u.2 then Census.strength T.s else 64 * cap speed T u

def priceAt (T : World C) (u : Spot T) :=
  (12+2*(1+ceilingAt T u+ceilingAt T u))*levelAt T u

theorem level_nn (T : World C) (u : Spot T) : 0 ≤ levelAt T u := by
  unfold levelAt;split
  · exact Blur.common_nn ..
  exact mul_nonneg (Blur.fee_nn _) (guard_nn ..)

theorem ceiling_nn (T : World C) (u : Spot T) : 0 ≤ ceilingAt T u := by
  unfold ceilingAt;split
  · exact Census.strength_nn _
  exact mul_nonneg (by norm_num) (stock_speed.cap.nn ..)

theorem price_nn (T : World C) (u : Spot T) : 0 ≤ priceAt T u := by
  have := level_nn T u;have := ceiling_nn T u;unfold priceAt;positivity

theorem some_range (T : World C) (a : T.Law) (x : T.Point) :
    ∃ t, Blur.Range T a x t (levelAt T (a,x)) := by
  unfold levelAt;split
  next h => exact ⟨_,Blur.common_range (h.sub (by decide : 10 ≤ 20))⟩
  exact ⟨_,Blur.all_range T a x⟩

theorem moves {a : T.Law} (he : a.1 = l++l') (hn : Near x₁ y₁ 1) :
    |wind T.mesh (travel a.2 l) l' y₁| ≤ ceilingAt T (a,x₁) := by
  unfold ceilingAt;split
  next h =>
    have hp := h.under.piece (u:=l) (w:=l') (v:=[]) (by simpa using he)
    exact hp.tight (hn.mono (by have := T.control.scope.large;omega))
  have ht : bound T.mesh l' y₁ ≤ speed T (a,y₁) := by
    unfold speed;rw [he];exact Speed.right ..
  have hc := cap_at (T:=T) (a:=a) stock_speed.nn hn
  norm_num [massAt] at hc
  exact (Speed.wind_bound ..).trans (ht.trans hc)

end Dyson.Static
