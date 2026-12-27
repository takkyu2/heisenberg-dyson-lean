module
public import Dyson.Scales.Rest

@[expose] public section
noncomputable section
namespace Dyson.Scales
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
open Dyson.Blur (middle smooth common)
open Dyson.Contact (stream)
open Dyson.Core.Dyadic (scale_pos)
open Dyson.Core.Shelter (boxAvg jump)
open Dyson.Patch (Ordinary budget budget_nn budget_rate)
open Dyson.Census (cost cost_size cost_pos)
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
variable {d₁ d₂ : Fin 3} {M : ℕ} [NeZero M]
variable {A D₁ D₂ J : Spot T → ℝ} {i₂ : Site 2}

theorem rest_rate : Rate (-1) (fun T : World C => rest T (span T.s)) := by
  have h : Size (-(1/4)) (fun s => (√(span s:ℝ))⁻¹) := by
    simp only [← sqrt_inv]
    exact span_inv.root.weaken (by norm_num)
  exact ((slope_rate.scale 12).mul (Rate.of_size h)).weaken (by norm_num)

theorem last_rate : Swift (last (C:=C)) := (top_stored.scale 3).fast Swift.far

theorem paired : Rate (-1) (fun T : World C => pairing (span T.s) T) :=
  (rest_rate.sum (last_rate _)).le fun T => chain (Blur.span_le T)

theorem exact_pairing (T : World C) : T.mean (Static.mainFlow T) = pairing (span T.s) T := by
  rw [pairing,T.law,T.law]
  congr 2;funext a
  exact Blur.mean_dual (span T.s) (middle T a) (stream a)

theorem current_rate : Rate (-1) (fun T : World C => T.mean (Static.mainFlow T)) :=
  paired.congr fun T => (exact_pairing T).symm

theorem estimate : Rate (-1) (fun T : World C => T.mean (Incoming.testFlow T)) := by
  apply (Static.transfer.sum current_rate).congr;intro T;ring

end Dyson.Scales
