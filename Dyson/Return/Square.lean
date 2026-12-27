module
public import Dyson.Return.Cold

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

theorem shell_cost (x : Site L) (f : Site L → ℝ) (hf : ∀ y, 0 ≤ f y)
    (S : Finset (Site L)) :
    (∑ y ∈ S, f y * distPower x y 36)^2 ≤
      (∑ y ∈ S, f y) * (∑ y ∈ S, f y * distPower x y 72) := by
  have ht := sum_mul_sq_le_sq_mul_sq S (fun y => √(f y))
    (fun y => √(f y)*distPower x y 36)
  simpa only [← mul_assoc,Real.mul_self_sqrt (hf _),mul_pow,sq_sqrt (hf _),
    distPower,← pow_mul,Nat.reduceMul] using ht

theorem shell_sqrt (x : Site L) (f : Site L → ℝ) (hf : ∀ y, 0 ≤ f y)
    (S : Finset (Site L)) :
    (∑ y ∈ S, √(f y) * distPower x y 15)^2 ≤
      16 * ∑ y ∈ S, f y * distPower x y 36 := by
  have he (y : Site L) :
      √(weight x y) * (√(f y)*distPower x y 18) = √(f y)*distPower x y 15 := by
    have h : √(weight x y) = ((1+(steps x y:ℝ))^3)⁻¹ := by
      rw [weight,one_div,sqrt_inv,massAt,show 6=3*2 by rfl,pow_mul,sqrt_sq (by positivity)]
    rw [h];unfold distPower;field_simp
  have ht := sum_mul_sq_le_sq_mul_sq S (fun y => √(weight x y))
    (fun y => √(f y)*distPower x y 18)
  simp only [he,mul_pow,sq_sqrt (hf _),sq_sqrt (weight_pos _ _).le] at ht
  have hh : ∑ y ∈ S, weight x y ≤ 16 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (weight_pos ..).le)).trans
      (sum_weight x)
  simp only [distPower,← pow_mul,Nat.reduceMul] at ht ⊢
  exact ht.trans (mul_le_mul_of_nonneg_right hh (sum_nonneg fun _ _ =>
    mul_nonneg (hf _) (by positivity)))

def weightCost (s t : ℝ) := 4*√(√(blip s))*(1+travelCost 72 t)

theorem cost_nn (s : ℝ) (ht : 0 ≤ t) : 0 ≤ weightCost s t := by
  have := travelCost_nn 72 ht;unfold weightCost;positivity

theorem tails (hx : ∑ y ∈ outside x (width s), course μ B r x y ≤ blip s)
    (h : bound μ r x ≤ t) :
    ∑ y ∈ outside x (width s), √(course μ B r x y)*distPower x y 15 ≤ weightCost s t := by
  let S := outside x (width s)
  let f := course μ B r x
  have hf : ∀ y, 0 ≤ f y := course_pos μ B r x
  have hn (y : Site L) : 0 ≤ f y * distPower x y 72 :=
    mul_nonneg (hf _) (dist_nn ..)
  have hh := ((sum_le_sum_of_subset_of_nonneg (s:=S) (subset_univ _) (fun y _ _ => hn y)).trans
    (flight μ B r x 72)).trans (travelCost_mono _ (bound_nn ..) h)
  have hg := (shell_cost x f hf S).trans (mul_le_mul hx hh
    (sum_nonneg fun _ _ => hn _) (blip_pos s).le)
  have he := le_sqrt_of_sq_le hg
  rw [Real.sqrt_mul (blip_pos s).le] at he
  have hp := travelCost_nn 72 ((bound_nn ..).trans h)
  have hv : √(travelCost 72 t) ≤ (1+travelCost 72 t)^2 := by
    have he : √(travelCost 72 t) ≤ 1+travelCost 72 t :=
      sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (travelCost 72 t)]⟩
    exact he.trans (le_self_pow₀ (by linarith) (by decide))
  unfold weightCost
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (sqrt_nonneg _),mul_assoc]
  apply (shell_sqrt x f hf S).trans
  rw [show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hv
    (sqrt_nonneg _))) (by norm_num)

end Dyson.Return
