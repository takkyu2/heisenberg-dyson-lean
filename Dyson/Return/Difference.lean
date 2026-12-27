module
public import Dyson.Return.Overlap

@[expose] public section
noncomputable section
namespace Dyson.Return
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

def difference (T : World C) (a : T.Law) (i : T.Point) := T.F a i-raised T (a,i)

def prices (s : ℝ) := (2/lump s+8)*(1+(1+(width s:ℝ))^15)
theorem prices_nn (s : ℝ) : 0 ≤ prices s := by
  have := lump_pos s;unfold prices;positivity

theorem price_size : Size 18 prices := by
  have hw : Size 1 (fun s => ((width s - 1:ℕ):ℝ)) := by
    apply width_size.mono
    filter_upwards with s;rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have h₁ := (Size.const 2).mul ((Size.const 2).mul (vol_size zero_le_one hw))
  have h₂ := (Size.const 1).add (((Size.const 1).add width_size).pow 15)
  apply (((h₁.add (Size.const 8)).mul h₂).weaken (by norm_num)).congr
  filter_upwards with s;unfold prices lump;rw [one_div, div_inv_eq_mul]

theorem diff_price {a : T.Law} {i j x : T.Point} (he : a.1 = l++l')
    (hj : Near x j (width T.s-1)) (hk : difference T a j = 0)
    (ha : lump T.s ≤ course T.mesh a.2 l j x) :
    √(course T.mesh a.2 l i x)*|difference T a i| ≤
    prices T.s * guardAt T (a,x) * distPower x i 15 := by
  have h0 := guard_nn T (a,x)
  let V := guardAt T (a,x)
  let d := distPower x i 15
  let b := distPower x j 15
  let W := (1+(width T.s:ℝ))^15
  have h1 : 1 ≤ d := dist_ge ..
  have h2 : b ≤ W := dist_mono (hj.mono (Nat.sub_le ..)) _
  have h3 : (d+b)*V ≤ (1+W)*V*d := by
    rw [mul_right_comm _ V d]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ W by unfold W;positivity)]) h0
  have h4 : energy T (a,i)+energy T (a,j) ≤ (1+W)*V*d := by
    rw [add_mul] at h3
    exact (add_le_add (guard_dist ..) (guard_dist ..)).trans h3
  have hr : |raised T (a,j)-raised T (a,i)| ≤ 8*((1+W)*V*d) := by
    apply (abs_sub_le _ (raised T (a,x)) _).trans
    rw [abs_sub_comm (raised T (a,j))]
    apply (add_le_add guard_all guard_all).trans
    change 8*b*V + 8*d*V ≤ _
    linarith only [h3]
  have hn : |difference T a i| ≤ |T.F a i-T.F a j| + |raised T (a,j)-raised T (a,i)| := by
    unfold difference at hk ⊢
    conv => rhs;rhs;arg 1;lhs;rw [← sub_eq_zero.mp hk]
    exact abs_sub_le ..
  have hm := diff (i:=i) T he (lump_pos T.s) ha
  have hp := lump_pos T.s
  apply (mul_le_mul_of_nonneg_left hn (sqrt_nonneg _)).trans
  rw [mul_add]
  apply (add_le_add hm ((mul_le_of_le_one_left (abs_nonneg _)
    (Real.sqrt_le_one.mpr (one_row ..))).trans hr)).trans
  apply (add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 2)) hp.le) _).trans_eq
  unfold prices W V d;ring

end Dyson.Return
