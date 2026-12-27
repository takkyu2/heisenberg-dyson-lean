module
public import Dyson.Scales.Mass

@[expose] public section
noncomputable section
namespace Dyson.Scales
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
open Dyson.Blur (middle smooth common)
open Dyson.Contact (stream)
open Dyson.Core.Dyadic (scale_pos)
open Dyson.Core.Shelter (boxAvg jump)
open Dyson.Patch (Ordinary budget budget_nn budget_rate)
open Dyson.Census (cost cost_size cost_pos)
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
variable {d₁ d₂ : Fin 3} {M : ℕ} [NeZero M]
variable {A D₁ D₂ J : Spot T → ℝ} {i₂ : Site 2}

def delta (T : World C) (x : T.Point) := shift x (field T)-field T

theorem plus (hx : Dual T (delta T x₁) p) (hy : Dual T (delta T y₁) q) :
    Dual T (delta T (x₁+y₁)) (p+q) := by
  have he : delta T (x₁+y₁) = delta T x₁ + shift x₁ (delta T y₁) := by
    ext u;simp only [delta,Pi.sub_apply,Pi.add_apply,shift,add_assoc];ring
  rw [he];exact hx.sum (hy.shifted _)

theorem axis (T : World C) (d : Fin 3) (k : ℕ) :
    Dual T (delta T (k • unitStep T.L d)) (k*slope T) := by
  induction k with
  | zero =>
    intro J _;simp [delta,shift]
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact plus ih (step_dual T d)

def line (T : World C) (k : ℕ) (i : Site 2) (d : Fin 3) :=
  (k*(i d).val) • unitStep T.L d

theorem line_bound (T : World C) (k : ℕ) (i : Site 2) (d : Fin 3) :
    Dual T (delta T (line T k i d)) (k*slope T) := by
  intro J hj
  apply (axis T d (k*(i d).val) J hj).trans
  apply mul_le_mul_of_nonneg_right _ (slope_nn _)
  exact Nat.cast_le.mpr (by
    simpa using Nat.mul_le_mul_left k (by have := (i d).val_lt;omega : (i d).val ≤ 1))

theorem corner (T : World C) (k : ℕ) (i : Site 2) :
    Dual T (delta T (jump T.L k i)) (3*k*slope T) := by
  have he : jump T.L k i = line T k i 0+line T k i 1+line T k i 2 := by
    ext d
    simp only [jump,line,Pi.add_apply,Pi.smul_apply]
    fin_cases d <;> simp [unitStep,nsmul_eq_mul]
  rw [he,show 3*k*slope T = k*slope T+k*slope T+k*slope T by ring]
  exact plus (plus (line_bound T k i 0) (line_bound T k i 1)) (line_bound T k i 2)

end Dyson.Scales
