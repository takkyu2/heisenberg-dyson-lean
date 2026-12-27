module
public import Dyson.Scales.Norm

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

set_option maxHeartbeats 450000 in
theorem triple (h : Current T J) (A D : Spot T → ℝ) :
    T.mean (fun u => A u*D u*|J u|) ≤ high T A*norm T D*√(√(fourth T.s)) := by
  have hp := schwarz T.mean (fun u => A u^2) (fun u => J u^2)
    (X:=T.mean (fun u => A u^4)) (Y:=fourth T.s)
    (by simp only [← pow_mul,Nat.reduceMul,le_refl])
    (by simp only [← pow_mul,Nat.reduceMul];exact h.four)
  have he := schwarz T.mean (fun u => A u * |J u|) D
    (by simpa only [mul_pow,sq_abs] using hp) le_rfl
  rw [Real.sqrt_mul (sqrt_nonneg _)] at he
  have he' (u) : A u*D u*|J u| = A u*|J u| * D u := mul_right_comm _ _ _
  simp_rw [he']
  unfold high norm
  rw [mul_right_comm]
  exact he

theorem dual_estimate (hp : ∀ u, |D₁ u| ≤ p*A u+D₂ u*J u) (hr : 0 ≤ p) :
    Dual T D₁ (p*(norm T A*√(square T.s))+high T D₂*norm T J*√(√(fourth T.s))) := by
  intro Y h
  apply (Avg.abs_le _ _).trans
  apply le_trans (b:=T.mean fun u => (p*A u+D₂ u*J u)*|Y u|)
  · exact Avg.mono _ fun u => by rw [abs_mul];exact mul_le_mul_of_nonneg_right (hp u) (abs_nonneg _)
  simp only [add_mul,Avg.add,mul_assoc p,Avg.scale]
  apply add_le_add _ (triple h _ _)
  exact mul_le_mul_of_nonneg_left (schwarz T.mean A (fun u => |Y u|) le_rfl
    (by simpa only [sq_abs] using h.two)) hr

end Dyson.Scales
