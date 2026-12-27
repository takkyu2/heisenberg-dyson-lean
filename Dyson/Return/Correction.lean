module
public import Dyson.Return.Drift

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

def rejected (T : World C) (u : Spot T) := ¬ Post T.g u.1 u.2

theorem rare_rejected : Rare (rejected (C:=C)) := by
  by_cases hc : 0 < C
  · apply (Swift.of_fast (exposed_fast hc)).computed
    · exact fun T => Avg.ge _ fun _ => one_nn _
    intro T;apply T.uniform;exact T.shape.regular.local_prob
  intro p;exact ⟨_,Size.rpow p, Eventually.of_forall fun T => (hc T.pos).elim⟩

def correctAt (T : World C) (u : Spot T) :=
  ((course T.mesh u.1.2 u.1.1.reverse *ᵥ difference T u.1) u.2 - difference T u.1 u.2) *
     mask u.1.2 (island T.g u.1) u.2

theorem masked_bound (T : World C) (u : Spot T) :
    |mask u.1.2 (island T.g u.1) u.2| ≤ Ledger.one (rejected T u)*(2*depthFee T u) := by
  unfold mask
  by_cases he : Post T.g u.1 u.2
  · simp [island_zero he,rejected,he,Ledger.one]
  simp only [rejected,Ledger.one,he,not_false_eq_true,ite_true,one_mul]
  split
  · rw [abs_zero];exact mul_nonneg (by norm_num) (stock_fee.nn ..)
  exact island_le T.control.base ..

theorem small_correct : Small (correctAt (C:=C)) := by
  have hs := stock_fee (C:=C) |>.scale (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := small_pair (rare_rejected.mom hs 2 (by decide)) back_stock.poly
  have h₂ := guard_rare rare_rejected (hs.mul lift_stored)
  apply (h₁.add h₂).dom
  intro T u;rw [correctAt,abs_mul]
  apply (mul_le_mul (diff_bound T u.1 u.2) (masked_bound T u) (abs_nonneg _)
    (add_nonneg (sqrt_nonneg _) (mul_nonneg (lift_stored.nn ..) (guard_nn ..)))).trans_eq
  ring

theorem unmask (T : World C) (a : T.Law) :
    difference T a ⬝ᵥ wind T.mesh a.2 a.1 =
    difference T a ⬝ᵥ adjust T.mesh a.2 a.1 (island T.g a) - ∑ x, correctAt T (a,x) := by
  by_cases hv : Valid T.g a
  · change _ = _ - ((course T.mesh a.2 a.1.reverse *ᵥ difference T a)-difference T a)
        ⬝ᵥ mask a.2 (island T.g a)
    have he := backwards T.mesh a.2 a.1
    rw [hv.2.1] at he
    rw [he,adjust,hv.2.1,dotProduct_sub,dotProduct_add,dotProduct_mulVec,
      ← mulVec_transpose,sub_dotProduct]
    ring
  simp [correctAt,diff_bad hv]

theorem residual : Swift (fun T : World C => T.mean fun u =>
    difference T u.1 u.2 * wind T.mesh u.1.2 u.1.1 u.2) := by
  apply (adjusted.add (small_correct.value.scale (-1))).congr
  intro T
  rw [neg_one_mul,← sub_eq_add_neg,← Avg.sub,T.law,T.law]
  congr 2;funext a;rw [sum_sub_distrib]
  exact (unmask T a).symm

end Dyson.Return
