module
public import Dyson.Flow.Load

@[expose] public section
noncomputable section
namespace Dyson.Flow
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

def share (T : World C) (u : Spot T) :=
  if Ordinary 20 T u.1 u.2 then budget 10 T u * totalAt T u else 0
theorem share_nn (T : World C) (u : Spot T) : 0 ≤ share T u := by
  unfold share;split
  · exact mul_nonneg (budget_nn ..) (total_nn ..)
  exact le_rfl

theorem share_sum (T : World C) (a : T.Law) (x : T.Point) :
    ∑ y ∈ ball x (span T.s), share T (a,y) ≤ totalFee T.s*budget 11 T (a,x) := by
  have ht := T.control.room
  by_cases h : Ordinary 10 T a x
  · apply le_trans _ (mul_le_mul_of_nonneg_right (sum_total h) (budget_nn ..))
    rw [Finset.sum_mul];apply sum_le_sum;intro y hy
    unfold share;split
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Patch.budget_move (mem_ball.mp hy) (by omega))
        (total_nn ..)
    exact mul_nonneg (total_nn ..) (budget_nn ..)
  apply le_trans _ (mul_nonneg (totalFee_nn T.positive.le) (budget_nn ..))
  exact le_of_eq (sum_eq_zero fun y hy => ite_eq_right (fun hh =>
    h (hh.move (mem_ball.mp hy).symm (by omega))))

theorem share_repeat (T : World C) (a : T.Law) (x : T.Point) :
    Patch.volume T.s * share T (a,x) ≤
    ∑ y, if x ∈ ball y (span T.s) then share T (a,x) else 0 := by
  have ht : univ.filter (fun y => x ∈ ball y (span T.s)) = ball x (span T.s) := by
    ext y;simp only [mem_filter,mem_univ,true_and,mem_ball];exact ⟨Near.symm,Near.symm⟩
  rw [← sum_filter,ht,sum_const,nsmul_eq_mul]
  by_cases he : Ordinary 20 T a x
  · exact mul_le_mul_of_nonneg_right ((T.shape.plenty he.under).trans
      (Nat.cast_le.mpr (card_le_card sdiff_subset))) (share_nn ..)
  simp [share,he]

theorem share_mean (T : World C) :
    T.mean (share T) ≤ ((Patch.volume T.s)⁻¹ * totalFee T.s) * T.mean (budget 11 T) := by
  rw [mul_assoc,le_inv_mul_iff₀ (Patch.vol_pos _),← Avg.scale,← Avg.scale]
  apply T.compare;intro a
  apply (sum_le_sum fun x _ => share_repeat T a x).trans
  rw [sum_comm]
  apply sum_le_sum;intro y _
  rw [← sum_filter,show univ.filter (· ∈ ball y (span T.s)) = ball y (span T.s) by ext;simp]
  exact share_sum ..

theorem share_rate : Rate (-1) (fun T : World C => T.mean (share T)) := by
  have hb : Rate 0 (fun T : World C => T.mean (budget 11 T)) := by
    apply ((budget_rate 11).root.weaken (by norm_num : (0:ℝ)/2 ≤ 0)).le
    intro T;apply le_sqrt_of_sq_le;rw [sq_abs];exact T.mean.square _
  have hf := ((Rate.of_size Patch.vol_inv).mul (Rate.of_size total_size)).mul hb
  exact (hf.weaken (by norm_num)).computed (fun _ => Avg.ge _ fun _ => share_nn ..) share_mean

end Dyson.Flow
