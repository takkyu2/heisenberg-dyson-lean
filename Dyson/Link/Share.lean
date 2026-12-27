module
public import Dyson.Link.Form

@[expose] public section
noncomputable section
namespace Dyson.Link
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Core.Network (M)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}
variable {f v E : Site L → ℝ} {z q p : ℝ} {U V : M (Site L)}
variable {A : Site L → Prop} {α : Type}

def Over (p : ℝ) (U : M (Site L)) (x y : Site L) :=
  p ≤ ∑ i, min (U x i) (U y i)

theorem over_distance (μ : Mesh L) (B : Finset (Site L)) (r : Story L)
    (h : ∑ i, |course μ B r x i-course μ B r y i| ≤ 1) :
    Over (1/2) (course μ B r) x y := by
  have ht : 2*∑ i, min (course μ B r x i) (course μ B r y i) =
      ∑ i, course μ B r x i + ∑ i, course μ B r y i -
      ∑ i, |course μ B r x i-course μ B r y i| := by
    rw [Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl;intro i _
    rcases le_total (course μ B r x i) (course μ B r y i) with he|he
    · rw [min_eq_left he,abs_of_nonpos (sub_nonpos.mpr he)];ring
    rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)];ring
  rw [course_sum,course_sum] at ht
  unfold Over;linarith

theorem Over.join (h : p ≤ course μ B r x i) (k : p ≤ course μ B r y i)
    (hp : 0 ≤ p) (w : Story L) : Over p (course μ B (r++w)) x y := by
  have he (j : Site L) (x : Site L) (ha : p ≤ course μ B r x i) :
      p*course μ (travel B r) w i j ≤ course μ B (r++w) x j := by
    rw [Flood.join,Matrix.mul_apply]
    apply (mul_le_mul_of_nonneg_right ha (course_pos ..)).trans
    exact single_le_sum (f:=fun z => course μ B r x z * course μ (travel B r) w z j)
      (fun _ _ => mul_nonneg (course_pos ..) (course_pos ..)) (mem_univ i)
  have hs := sum_le_sum (s:=univ) fun j _ => le_min (he j x h) (he j y k)
  rw [← Finset.mul_sum,course_sum,mul_one] at hs
  exact hs

theorem Over.diff (h : Over p (course μ B r) x y) (f : Site L → ℝ) :
    p * (f x-f y)^2 ≤ 2*(row μ B r f x + row μ B r f y) := by
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  simp only [row,sqRow,Finset.sum_mul,← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum;intro i _
  have hu := course_pos μ B r x i
  have hv := course_pos μ B r y i
  apply (mul_le_mul_of_nonneg_left
    (show (f x-f y)^2 ≤ 2*((f x-f i)^2+(f y-f i)^2) by
      nlinarith [sq_nonneg (f x+f y-2*f i)]) (le_min hu hv)).trans
  rw [mul_left_comm _ 2,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) (by norm_num)

end Dyson.Link
