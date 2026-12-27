module
public import Dyson.Patch.Point

@[expose] public section
noncomputable section
namespace Dyson.Patch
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

theorem budget_sum (T : World C) (a : T.Law) (x : T.Point) :
    ∑ y ∈ ball x (9*radius T.s), energy T (a,y) ≤
    (1+spread 9 T.s)*volume T.s*budget 10 T (a,x) := by
  let V := budget 10 T (a,x)
  have hv : 0 ≤ V := budget_nn ..
  have hp := vol_pos T.s
  let W := Geometry.vol (9*radius T.s)
  have hw : 0 ≤ W := by unfold W Geometry.vol;positivity
  have hs : ∑ y ∈ ball x (9*radius T.s), energy T (a,y)^2 ≤
      V^2 * volume T.s := by
    unfold V
    simp only [energy,sq_sqrt (energy_nn ..),budget_sq]
    exact sum_le_sum_of_subset_of_nonneg (ball_mono x (by omega)) (fun _ _ _ => energy_nn ..)
  have he : (1+spread 9 T.s)*volume T.s = volume T.s + W := by
    rw [spread,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  rw [he]
  apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg hp.le hw) hv)
  apply (cs_sum _ _).trans
  apply (mul_le_mul (card_ball ..) hs (sum_nonneg fun _ _ => sq_nonneg _) hw).trans
  rw [mul_pow,mul_comm (V^2),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change W*volume T.s ≤ _
  nlinarith [mul_nonneg hw hp.le]

def rawFee (s : ℝ) := 4*(1+spread 9 s)+spread 9 s*lengthFee s
theorem raw_size : Size 0 rawFee :=
  ((Size.const _).prod ((Size.const _).sum (spread_size 9))).sum
    ((spread_size 9).prod length_size)
theorem raw_nn (s : ℝ) : 0 ≤ rawFee s := by
  have := spread_nn 9 s;have := length_pos s;unfold rawFee;positivity

def rangeCost (T : World C) (a : T.Law) (x y : T.Point) :=
  4*energy T (a,y)+lengthFee T.s*budget 10 T (a,x)

theorem range_nn (T : World C) (a : T.Law) (x y : T.Point) : 0 ≤ rangeCost T a x y :=
  add_nonneg (mul_nonneg (by norm_num) (pos_energy ..))
    (mul_nonneg (length_pos _).le (budget_nn ..))

theorem total_cost (T : World C) (a : T.Law) (x : T.Point) :
    ∑ y ∈ ball x (9*radius T.s), rangeCost T a x y ≤
    rawFee T.s*volume T.s*budget 10 T (a,x) := by
  simp only [rangeCost,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  rw [mul_left_comm (lengthFee T.s)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (budget_sum T a x) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_right (card_ball ..)
      (mul_nonneg (length_pos _).le (budget_nn ..)))).trans_eq
  have he : spread 9 T.s*volume T.s = Geometry.vol (9*radius T.s) :=
    div_mul_cancel₀ _ (vol_pos _).ne'
  rw [← he];unfold rawFee;ring

end Dyson.Patch
