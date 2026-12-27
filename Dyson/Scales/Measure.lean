module
public import Dyson.Scales.Slope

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

def slope (T : World C) :=
  cheap T.s*(norm T (budget 10 T)*√(square T.s))+
    high T (exception T)*norm T (basic T)*√(√(fourth T.s))

theorem slope_nn (T : World C) : 0 ≤ slope T := by
  have := cheap_nn T.s;unfold slope norm high;positivity

theorem slope_rate : Rate (-(3/4)) (slope (C:=C)) := by
  have hb := ((budget_rate (C:=C) 10).root.mul (Rate.of_size square_size).root)
  have he := (Rate.of_size cheap_size).mul hb
  have ht := (exception_four (C:=C)).mul basic_rate.root.poly
  exact (he.weaken (by norm_num)).sum ((ht.mul (Rate.of_size fourth_size).root.root.poly) _)

theorem step_dual (T : World C) (d : Fin 3) : Dual T (step d T) (slope T) :=
  dual_estimate (pointwise T d) (cheap_nn T.s)

def massScale (T : World C) (u : Spot T) := (1+4*depthFee T u)^6
def magnitude (T : World C) (u : Spot T) := |T.F u.1 u.2|
def outer (T : World C) (u : Spot T) := Blur.fee T.s*factorAt T u
theorem stock_scale : Stock (massScale (C:=C)) :=
  ((Stock.const zero_le_one).add (stock_fee.scale (by norm_num : (0:ℝ) ≤ 4))).pow 6

theorem stock_weight : Stock (outer (C:=C)) := Incoming.stock_fee.mul stock_factor

theorem raised_le (T : World C) (u : Spot T) :
    |raised T u| ≤ massScale T u * cap magnitude T u := by
  by_cases h : Valid T.g u.1
  · have ht := cap_at (F:=magnitude) (T:=T) (a:=u.1) (fun _ _ => abs_nonneg _)
      (place_near T.control h.2.2.2 u.2)
    simp only [massAt,Nat.cast_mul,Nat.cast_ofNat] at ht
    simpa only [massScale,depthFee,Link.fee,Ledger.one,ite_eq_left h.2.2.2,one_mul,
      magnitude,raised,Link.ext] using ht
  have hn := mul_nonneg (stock_scale.nn T u)
    (cap_nn (F:=magnitude) (fun _ _ => abs_nonneg _) T u)
  rw [raised,Link.ext,T.test.masked u.1 h,Pi.zero_apply,abs_zero];exact hn

end Dyson.Scales
