module
public import Dyson.Flow.Combine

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

def off (s : ℝ) := Distant.loss (dust s) (gauge s)
theorem off_pos (s : ℝ) : 0 < off s := Distant.loss_pos ..
theorem off_fast : Fast off := by
  have h := ((Growth.quick (show (0:ℝ) < 1 by norm_num) 12).const 12).sum
    ((dust_fast.mul (dust_fast 0)).const 6)
  apply h.congr;filter_upwards with s;simp [off,Distant.loss,sq]

theorem lost (h : Piece μ s r B Z i) (hi : i ∉ B) (y : Site L) :
    course μ B r i y ≤ course μ Z r i y + 2*off s := by
  rw [← sub_le_iff_le_add']
  exact (le_abs_self _).trans ((single_le_sum
    (f:=fun j => |course μ B r i j-course μ Z r i j|)
    (fun _ _ => abs_nonneg _) (mem_univ y)).trans (h.comparison (Near.self ..) hi).2)

def out (s : ℝ) (i : Site L) := univ \ ball i (radius s)

theorem outside (h : Piece μ s r B Z i) (hi : i ∉ B) :
    ∑ y ∈ out s i, course μ B r i y ≤ 3*off s := by
  obtain ⟨ρ,hρ,he⟩ := Distant.chance (factor_nn s) (zero_le_one.trans h.scope.one)
    h.dur h.scope.bound h.few
  have hz : i ∉ Z := fun hu => hi (h.sub hu)
  have ht := Distant.far_bound h.group.reg hz hρ (radius s)
  have hw : ∑ y ∈ out s i, course μ Z r i y ≤ off s := by
    have ha := course_eval μ Z r i (fun y => Ledger.one (¬ Near i y (radius s)))
    have hm : univ.filter (fun y => ¬Near i y (radius s)) = out s i := by
      ext x;simp [out,mem_ball]
    simp only [Ledger.one,mul_ite,mul_one,mul_zero,← sum_filter,hm] at ha
    rw [ha]
    apply le_trans _ (ht.trans (le_trans _ he))
    · apply Avg.mono;intro w
      exact Ramp.one_mono (fun hn hs => hn (hs.at_end μ.wide))
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) μ.nn)
      (Screen.hits_nn _))
  have hd : ∑ y ∈ out s i, (course μ B r i y-course μ Z r i y) ≤ 2*off s := by
    apply le_trans _ (h.comparison (Near.self ..) hi).2
    apply le_trans (sum_le_sum fun _ _ => le_abs_self _)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [sum_sub_distrib] at hd
  linarith only [hw,hd]

end Dyson.Incoming
