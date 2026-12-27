module
public import Dyson.Pool.Rare

@[expose] public section
noncomputable section
namespace Dyson.Pool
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

open Dyson.Core.Sweeps (steps within steps_le steps_symm)

def massAt (j : ℕ) := (1+(j:ℝ))^6
def weight (x y : Site L) := 1 / massAt (steps x y)
theorem mass_one (j : ℕ) : 1 ≤ massAt j :=
  one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
theorem mass_pos (j : ℕ) : 0 < massAt j := zero_lt_one.trans_le (mass_one _)
theorem weight_pos (x y : Site L) : 0 < weight x y := one_div_pos.mpr (mass_pos _)
theorem weight_le (x y : Site L) : weight x y ≤ 1 := one_div_le_one_div_of_le zero_lt_one
  (mass_one _) |>.trans (by norm_num)
theorem weight_symm (x y : Site L) : weight x y = weight y x := by
  rw [weight,weight,steps_symm]

theorem price_sum (N : ℕ) : ∑ j ∈ range N, (1/massAt j)*Geometry.vol j ≤ 16 := by
  let v (j : ℕ) := 16/(1+(j:ℝ))
  have hb (j : ℕ) : (1/massAt j)*Geometry.vol j ≤ v j - v (j+1) := by
    have ht : Geometry.vol j ≤ (2*(1+(j:ℝ)))^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith : 2*(j:ℝ)+1 ≤ 2*(1+j)) _
    apply (mul_le_mul_of_nonneg_left ht (one_div_pos.mpr (mass_pos j)).le).trans
    unfold v massAt;push_cast
    field_simp
    nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  apply (sum_le_sum (s:=range N) fun j _ => hb j).trans
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold v;positivity)).trans_eq (by simp [v])

theorem sum_weight (x : Site L) : ∑ y, weight x y ≤ 16 := by
  apply le_trans _ (price_sum (L+1))
  apply le_trans (b:=∑ j ∈ range (L+1), ∑ y,
    if y ∈ ball x j then 1/massAt j else 0)
  · rw [sum_comm];apply sum_le_sum;intro y _
    have ht : steps x y ∈ range (L+1) := mem_range.mpr (Nat.lt_succ_of_le (steps_le (ball_all ..)))
    apply le_trans _ (single_le_sum
      (f:=fun j => if y ∈ ball x j then 1/massAt j else 0)
      (fun j _ => by split;exact (one_div_pos.mpr (mass_pos _)).le;exact le_rfl) ht)
    rw [ite_eq_left (mem_ball.mpr (within x y))];exact le_rfl
  apply sum_le_sum;intro j _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (card_ball ..) (one_div_pos.mpr (mass_pos _)).le

end Dyson.Pool
