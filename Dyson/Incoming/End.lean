module
public import Dyson.Incoming.Combine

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

def testFlow (T : World C) (u : Spot T) :=
  T.F u.1 u.2 * (course T.mesh u.1.2 u.1.1 *ᵥ wind T.mesh u.1.2 u.1.1) u.2
def softFlow (T : World C) (u : Spot T) := smooth T u.1 u.2 * wind T.mesh u.1.2 u.1.1 u.2

theorem pairing (T : World C) (a : T.Law) :
    ∑ x, (testFlow T (a,x)-softFlow T (a,x)) =
    ∑ x, (dev T (a,x)+Return.difference T a x*wind T.mesh a.2 a.1 x) := by
  by_cases hv : Valid T.g a
  · have ht := backwards T.mesh a.2 a.1
    rw [hv.2.1] at ht
    rw [sum_sub_distrib]
    change T.F a ⬝ᵥ (course T.mesh a.2 a.1 *ᵥ wind T.mesh a.2 a.1) - _ = _
    rw [dotProduct_mulVec,← mulVec_transpose,← ht,dotProduct,← sum_sub_distrib]
    apply sum_congr rfl;intro x _
    unfold softFlow dev offset reverseRow Return.difference;ring
  simp [testFlow,softFlow,dev,offset,Return.difference,raised,Link.ext,
    T.test.masked a hv]

theorem replacement :
    Rate (-1) (fun T : World C => T.mean (testFlow T)-T.mean (softFlow T)) := by
  apply (dev_rate.sum (Return.residual _)).congr
  intro T;rw [← Avg.add,← Avg.sub,T.law,T.law]
  congr 2;funext a;exact (pairing T a).symm

end Dyson.Incoming
