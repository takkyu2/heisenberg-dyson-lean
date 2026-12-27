module
public import Dyson.Blur.Face

@[expose] public section
noncomputable section
namespace Dyson.Blur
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
open Dyson.Patch (Ordinary budget center budget_nn chargeFee charge_nn)
open Dyson.Core.Shelter (extend boxAvg)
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

def initial (T : World C) (a : T.Law) := mean (span T.s) fun y => raised T (a,y)
def middle (T : World C) (a : T.Law) := mean (span T.s) (initial T a)
def smooth (T : World C) (a : T.Law) := mean (span T.s) (middle T a)

def Range (T : World C) (a : T.Law) (x : T.Point) (t p : ℝ) :=
  ∀ y, Near x y (7*radius T.s) → |initial T a y-t| ≤ p

theorem span_le (T : World C) : span T.s ≤ T.L := by
  have := T.control.room;have := T.control.low;have := T.shape.full
  change span T.s ≤ Core.side T.k;omega

def fee (s : ℝ) := 8*(1+((8*radius s:ℕ):ℝ))^15
theorem fee_size : Size 8 fee :=
  ((Size.const 8).mul (((Size.const 1).add (Patch.near_size 8)).pow 15)).weaken (by norm_num)
theorem fee_nn (s : ℝ) : 0 ≤ fee s := by unfold fee;positivity

def common (T : World C) (u : Spot T) := chargeFee T.s * budget 10 T u
theorem common_nn (T : World C) (u : Spot T) : 0 ≤ common T u :=
  mul_nonneg (charge_nn _) (budget_nn ..)

theorem common_range (h : Ordinary 10 T a₁ x₁) :
    Range T a₁ x₁ (center T a₁ x₁) (common T (a₁,x₁)) := by
  intro y hy
  apply (mean_on (span_le T) hy
    (by have := T.control.room;omega : 7*radius T.s+span T.s ≤ 8*radius T.s) _ _).trans
  apply (div_le_iff₀ (show 0 < (span T.s:ℝ)^3 from Patch.vol_pos _)).mpr
  apply (Patch.raised_total h).trans_eq
  unfold common Patch.volume;ring

theorem all_range (T : World C) (a : T.Law) (x : T.Point) :
    Range T a x (raised T (a,x)) (fee T.s * guardAt T (a,x)) := by
  intro y hy
  apply mean_close;intro z hz
  rw [abs_sub_comm]
  exact guard_all.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Return.dist_mono ((hy.trans hz).mono (by have := T.control.room;omega :
      7*radius T.s+span T.s ≤ 8*radius T.s)) 15) (by norm_num)) (guard_nn ..))

theorem Range.mid ( h : Range T a₁ x₁ t p) (hy : Near x₁ y₁ (6*radius T.s)) :
    |middle T a₁ y₁-t| ≤ p := by
  apply mean_close;intro z hz
  exact h z ((hy.trans hz).mono (by have := T.control.room;omega))

theorem Range.last (h : Range T a₁ x₁ t p) (hy : Near x₁ y₁ (5*radius T.s)) :
    |smooth T a₁ y₁-t| ≤ p := by
  apply mean_close;intro z hz
  exact h.mid ((hy.trans hz).mono (by have := T.control.room;omega))

theorem Range.first (h : Range T a₁ x₁ t p) (hy : Near x₁ y₁ (6*radius T.s)) (d : Fin 3) :
    |grad d (middle T a₁) y₁| ≤ 2*p/span T.s := by
  apply face (t:=t);intro z hz
  exact h z ((hy.trans hz).mono (by have := T.control.room;have := T.control.big;omega))

theorem Range.second (h : Range T a₁ x₁ t p) (hy : Near x₁ y₁ (5*radius T.s)) (d : Fin 3) :
    |grad d (smooth T a₁) y₁| ≤ 2*p/span T.s := by
  apply face (t:=t);intro z hz
  exact h.mid ((hy.trans hz).mono (by have := T.control.room;have := T.control.big;omega))

theorem Range.two (h : Range T a₁ x₁ t p) (hy : Near x₁ y₁ (5*radius T.s)) (d j : Fin 3) :
    |grad d (grad j (smooth T a₁)) y₁| ≤ 2*(2*p/span T.s)/span T.s := by
  rw [smooth,grad_mean j]
  apply face (t:=0);intro z hz
  rw [sub_zero]
  exact h.first ((hy.trans hz).mono (by have := T.control.room;have := T.control.big;omega)) _

end Dyson.Blur
