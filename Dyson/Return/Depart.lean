module
public import Dyson.Return.Difference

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

def localPrice (T : World C) (u : Spot T) :=
  prices T.s * guardAt T u * weightCost T.s (reverseSpeed T u)

theorem price_pos (T : World C) (u : Spot T) : 0 ≤ localPrice T u :=
  mul_nonneg (mul_nonneg (prices_nn _) (guard_nn ..)) (cost_nn _ (bound_nn ..))

theorem depart {a : T.Law} {x y : T.Point} (he : a.1 = l++l') (hp : Post T.g a y)
    (hn : Near x y 1) (hi : x ∉ travel a.2 l) :
    |((course T.mesh a.2 l)ᵀ *ᵥ difference T a) x| ≤ localPrice T (a,x) := by
  have hs := T.control.base
  have hd := hs.wide
  have hc := (post_safe hp).1 x (hn.symm.mono (by omega))
  unfold Alarm.Cooled at hc;rw [he,List.reverse_append] at hc
  have ho := cold_exit hs ((Speed.after T.mesh _ _ _ _).trans hc.le) (travel a.2 l)
  have hb : bound T.mesh l.reverse x ≤ reverseSpeed T (a,x) := by
    change _ ≤ bound T.mesh a.1.reverse x
    rw [he,List.reverse_append];exact Speed.right ..
  have ht := tails ho hb
  obtain ⟨j,hj,hk⟩ := inner hs ho
  rw [backwards,transpose_apply] at hk
  have hz : ∀ i, Near x i (width T.s-1) → course T.mesh a.2 l i x ≠ 0 →
      difference T a i = 0 := by
    intro i hm hg
    exact sub_eq_zero.mpr (ext_eq hp ((hm.symm.trans hn).mono (by omega))
      (close_hole hi hg) _).symm
  have hq := hz j hj ((lump_pos _).trans_le hk).ne'
  simp only [backwards,transpose_apply] at ht
  rw [mulVec,dotProduct,← partition x (width T.s)]
  simp only [transpose_apply]
  rw [show (∑ i ∈ ball x (width T.s-1), course T.mesh a.2 l i x*difference T a i) = 0 from
    sum_eq_zero fun i hm => by
      by_cases hg : course T.mesh a.2 l i x = 0
      · rw [hg,zero_mul]
      rw [hz i (mem_ball.mp hm) hg,mul_zero],zero_add]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (mul_nonneg (prices_nn _) (guard_nn ..)))
  rw [mul_sum];apply sum_le_sum;intro i _
  rw [abs_mul,abs_of_nonneg (course_pos ..)]
  conv => lhs;lhs;rw [← Real.mul_self_sqrt (course_pos ..)]
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (diff_price (i:=i) he hj hq hk) (sqrt_nonneg _)).trans_eq
  ring

end Dyson.Return
