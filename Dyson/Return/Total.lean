module
public import Dyson.Return.Rings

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
open Dyson.Grain (increment)
open Dyson.Cuts (cuts)
open Dyson.Flood (strike)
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

def tollAt (T : World C) (u : Spot T) := (6*T.s+hits T u)*feeBill T u

theorem toll_stored : Stock (tollAt (C:=C)) :=
  ((Stock.time.scale (by norm_num : (0:ℝ) ≤ 6)).add stock_hits).mul fee_stored

def remAt (T : World C) (u : Spot T) :=
  cuts u.1.1 fun l c _ => ((course T.mesh u.1.2 l)ᵀ *ᵥ difference T u.1) u.2 *
    adjust T.mesh (travel u.1.2 l) [c] (island T.g u.1) u.2

theorem diff_bad {a : T.Law} (hn : ¬Valid T.g a) : difference T a = 0 := by
  ext x
  simp [difference,raised,Link.ext,T.test.masked a hn]

theorem remainder (T : World C) (u : Spot T) :
    |remAt T u| ≤ localPrice T u * tollAt T u := by
  obtain ⟨a,x⟩ := u
  have hn := price_pos T (a,x)
  by_cases hv : Valid T.g a
  · have ht : cuts a.1 (fun _ c _ =>
        localPrice T (a,x)*((6*T.mesh.d+strike c x)*feeBill T (a,x))) =
        localPrice T (a,x)*tollAt T (a,x) := by
      rw [Cuts.scale,Cuts.mul,Cuts.add,constant,hv.1,mul_left_comm _ (6:ℝ)]
      unfold tollAt hits rings
      rw [show (↑(T.g.n+T.g.n):ℝ)*T.mesh.d = T.s from T.g.length]
    rw [← ht]
    apply Cuts.bound;intro l c l' he
    rw [abs_mul]
    by_cases hz : adjust T.mesh (travel a.2 l) [c] (island T.g a) x = 0
    · rw [hz,abs_zero,mul_zero]
      exact mul_nonneg hn (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) T.mesh.hd.le)
        (strike_nn ..)) (fee_stored.nn ..))
    obtain ⟨hi,y,hp,hy⟩ := adjust_support T.control.base hv.2.2.2 hz
    exact mul_le_mul (depart he hp hy hi) (adjust_cost T a c x _) (abs_nonneg _) hn
  simp only [remAt,diff_bad hv,mulVec_zero,Pi.zero_apply,zero_mul,Cuts.zero,abs_zero]
  exact mul_nonneg hn (toll_stored.nn ..)

theorem rem_small : Small (remAt (C:=C)) := by
  have hp := (price_size.mul_fast (blip_fast.root.root.const 4))
  have hs := toll_stored (C:=C) |>.mul ((Stock.const zero_le_one).add (stock_flight stock_reverse 72))
  apply (guard_swift hs (Swift.of_fast hp)).dom
  intro T u;apply (remainder T u).trans_eq
  unfold localPrice weightCost;ring

theorem adjusted : Swift (fun T : World C => T.mean fun u =>
    difference T u.1 u.2 * adjust T.mesh u.1.2 u.1.1 (island T.g u.1) u.2) := by
  apply rem_small.value.congr
  intro T;rw [T.law,T.law]
  congr 2;funext a
  exact (adjust_split T.mesh a.2 a.1 (island T.g a) (difference T a)).symm

end Dyson.Return
