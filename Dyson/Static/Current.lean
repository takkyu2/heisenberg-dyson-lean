module
public import Dyson.Static.Lap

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

theorem series (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ) :
    cuts r (fun l c _ => current (travel B l) f c) =
    Shelter.integral (fun e => (axis e:ℝ)*f e.1) B (tape r) := by
  induction r generalizing B with
  | nil => rfl
  | cons c r ih =>
    simp only [cuts,travel_nil,travel_front,ih]
    cases c with
    | none => simp [tape,current]
    | some e =>
      rw [tape,Shelter.integral,current,drive]
      have he : Bridge.advance B (e,true) = send B (some e) := rfl
      rw [he]

theorem current_sum (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ) :
    cuts r (fun l c _ => current (travel B l) f c) = f ⬝ᵥ stream (r,B) := by
  rw [series,Shelter.line,Fintype.sum_prod_type]
  simp [dotProduct,axis,stream,Shelter.axisFlux,ite_mul]

theorem work_one (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (r : Story L) :
    work μ B c (wind μ (send B c) r) = wind μ B (c::r)-wind μ (send B c) r := by
  have ht := Drag.wind_join μ B [c] r
  rw [show [c]++r=c::r from rfl,Flood.front,empty,mul_one,travel_front,travel_nil] at ht
  rw [ht];rfl

theorem work_sum (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ) :
    cuts r (fun l c w => f ⬝ᵥ work μ (travel B l) c (wind μ (send (travel B l) c) w)) =
    f ⬝ᵥ wind μ B r := by
  induction r generalizing B with
  | nil => simp
  | cons c r ih =>
    simp only [cuts,travel_nil,travel_front,ih]
    rw [work_one,dotProduct_sub,sub_add_cancel]

end Dyson.Static
