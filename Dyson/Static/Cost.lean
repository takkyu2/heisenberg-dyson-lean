module
public import Dyson.Static.Price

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

def constantAt (s : ℝ) := (12+2*(1+Census.strength s+Census.strength s))*Patch.chargeFee s
theorem constant_size : Size 0 constantAt :=
  ((Size.const 12).sum ((Size.const 2).prod (((Size.const 1).sum
    Census.strength_size).sum Census.strength_size))).prod Patch.charge_size
theorem constant_nn (s : ℝ) : 0 ≤ constantAt s := by
  have := Census.strength_nn s;have := Patch.charge_nn s;unfold constantAt;positivity

def badFee (T : World C) (u : Spot T) :=
  (12+2*(1+64*cap speed T u+64*cap speed T u))*Blur.fee T.s*Flow.totalCap T u
theorem bad_stored : Stock (badFee (C:=C)) := by
  have h := stock_speed (C:=C) |>.cap.scale (by norm_num : (0:ℝ) ≤ 64)
  have k := (((Stock.const zero_le_one).add h).add h).scale (by norm_num : (0:ℝ) ≤ 2)
  exact (((Stock.const (by norm_num : (0:ℝ) ≤ 12)).add k).mul Incoming.stock_fee).mul Flow.cap_stock

def billAt (T : World C) (u : Spot T) :=
  constantAt T.s*share T u +
  Ledger.one (¬ Ordinary 20 T u.1 u.2)*(badFee T u*guardAt T u)

theorem bill_pos (T : World C) (u : Spot T) : 0 ≤ billAt T u :=
  add_nonneg (mul_nonneg (constant_nn _) (share_nn ..)) (mul_nonneg (one_nn _)
    (mul_nonneg (bad_stored.nn ..) (guard_nn ..)))

theorem bill_rate : Rate (-1) (fun T : World C => T.mean (billAt T)) := by
  have h := ((Rate.of_size (C:=C) constant_size).mul share_rate).weaken (by norm_num :
    (0:ℝ)+ -1 ≤ -1)
  apply (h.sum ((guard_rare (Patch.rare_ordinary 20) bad_stored).value _)).congr
  intro T;rw [← Avg.scale,← Avg.add];rfl

theorem price_cost (hv : Valid T.g a₁) (x : T.Point) :
    priceAt T (a₁,x)*totalAt T (a₁,x) ≤ billAt T (a₁,x) := by
  by_cases h : Ordinary 20 T a₁ x
  · simp only [priceAt,billAt,levelAt,ceilingAt,share,Ledger.one,h,ite_true,
      not_true_eq_false,ite_false,zero_mul,add_zero,constantAt,Blur.common]
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left (Flow.total_cap hv x) (price_nn ..)).trans_eq
  simp only [priceAt,billAt,levelAt,ceilingAt,share,Ledger.one,h,ite_false,not_false_eq_true,
    ite_true,one_mul,mul_zero,zero_add,badFee]
  ring

end Dyson.Static
