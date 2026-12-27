module
public import Dyson.Static.Cost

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

def mainFlow (T : World C) (u : Spot T) := smooth T u.1 u.2 * stream u.1 u.2

theorem subtract (T : World C) (a : T.Law) :
    |∑ x, (Incoming.softFlow T (a,x)-mainFlow T (a,x))| ≤ ∑ x, billAt T (a,x) := by
  by_cases hv : Valid T.g a
  · rw [sum_sub_distrib]
    apply (compare (covers_smooth T a)).trans
    apply sum_le_sum;intro x _
    apply le_trans _ (price_cost hv x)
    apply (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (lap_price T a x) (Flow.latter_nn ..))).trans
    unfold first totalAt
    have he := mul_nonneg (price_nn T (a,x)) (abs_nonneg (wind T.mesh a.2 a.1 x))
    linarith only [he]
  have hz : smooth T a = 0 := by
    funext x
    simp [smooth,Blur.middle,Blur.initial,Blur.mean,raised,Link.ext,T.test.masked a hv]
  simp only [Incoming.softFlow,mainFlow,hz,Pi.zero_apply,zero_mul,sub_zero,sum_const_zero,abs_zero]
  exact sum_nonneg fun _ _ => bill_pos ..

theorem reduce : Rate (-1) (fun T : World C =>
    T.mean (Incoming.softFlow T) - T.mean (mainFlow T)) := by
  apply bill_rate.le
  intro T;rw [← Avg.sub,T.law,T.law,abs_div,abs_of_pos (Gas.vol_pos _)]
  apply div_le_div_of_nonneg_right _ (Gas.vol_pos _).le
  exact (Avg.abs_le _ _).trans (Avg.mono _ (subtract T))

theorem transfer : Rate (-1) (fun T : World C =>
    T.mean (Incoming.testFlow T) - T.mean (mainFlow T)) := by
  apply (Incoming.replacement.sum reduce).congr
  intro T;ring

end Dyson.Static
