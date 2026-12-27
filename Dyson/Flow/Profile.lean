module
public import Dyson.Blur.Range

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

def shell (k : ℕ) (x y : Site L) :=
  3 * Ledger.one (Near x y (k+1)) / (1+(k:ℝ))^3
def cost (R : ℕ) (x y : Site L) := ∑ k ∈ range R, shell k x y
def profile (R : ℕ) (Z : Finset (Site L)) (x : Site L) :=
  1/(1+(R:ℝ))^2 + ∑ y ∈ Z, cost R x y

theorem shell_nn (k : ℕ) (x y : Site L) : 0 ≤ shell k x y :=
  div_nonneg (mul_nonneg (by norm_num) (one_nn _)) (by positivity)
theorem cost_nn (R : ℕ) (x y : Site L) : 0 ≤ cost R x y := sum_nonneg fun _ _ => shell_nn ..
theorem profile_nn (R : ℕ) (Z : Finset (Site L)) (x : Site L) : 0 ≤ profile R Z x :=
  add_nonneg (by positivity) (sum_nonneg fun _ _ => cost_nn ..)

theorem annulus (n : ℕ) :
    1/(1+(n:ℝ))^2 ≤ 1/(1+((n+1:ℕ):ℝ))^2 + 3/(1+(n:ℝ))^3 := by
  push_cast
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  field_simp
  nlinarith

theorem profile_step (hy : y ∈ Z) (hn : Near x y (n+1)) :
    profile n Z x ≤ profile (n+1) Z x := by
  have ht := single_le_sum (f:=shell n x) (fun _ _ => shell_nn ..) hy
  rw [shell,Ledger.one,ite_eq_left hn,mul_one] at ht
  simp only [profile,cost,sum_range_succ,sum_add_distrib]
  linarith only [annulus n,ht]

theorem sum_shell (S : Finset (Site L)) (y : Site L) (n : ℕ) :
    ∑ x ∈ S, shell n x y ≤ 81 := by
  have ht : ∑ x ∈ S, Ledger.one (Near x y (n+1)) ≤ Geometry.vol (n+1) := by
    simp only [Ledger.one,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply le_trans _ (card_ball y (n+1))
    exact Nat.cast_le.mpr (card_le_card fun _ hx => (mem_filter.mp hx).2.symm)
  simp only [shell,← sum_div,← Finset.mul_sum]
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)).trans
  unfold Geometry.vol;push_cast
  calc
    _ ≤ 3*(3*(1+(n:ℝ)))^3 := by gcongr;linarith
    _ = _ := by ring

theorem sum_cost (S : Finset (Site L)) (y : Site L) (R : ℕ) :
    ∑ x ∈ S, cost R x y ≤ 81*R := by
  unfold cost;rw [sum_comm]
  exact (sum_le_sum (fun n _ => sum_shell S y n)).trans_eq (by simp [mul_comm])

end Dyson.Flow
