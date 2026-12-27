module
public import Dyson.Static.Incident

@[expose] public section
noncomputable section
namespace Dyson.Static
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
open Dyson.Blur (grad smooth)
open Dyson.Core.Shelter (net free)
open Dyson.Contact (stream tape)
open Dyson.Flow (share share_rate share_nn incidence count latter totalAt)
open Dyson.Core.Ledger (one_nn)
open Dyson.Land (duration)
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
variable {d₁ d₂ : Fin 3} {l₄ : Story T.L} {U : Site L → ℝ} {A : Edge L → ℝ}

def lap (f : Site L → ℝ) (x : Site L) :=
  ∑ d : Fin 3, grad d (grad d f) (x-unitStep L d)

theorem by_direction (f v : Site L → ℝ) (d : Fin 3) :
    ∑ x, region f v (x,d) = ∑ x, grad d (grad d f) (x-unitStep L d)*v x := by
  let a := unitStep L d
  have hh := Equiv.sum_comp (Equiv.addRight a) (fun x => grad d f (x-a)*v x)
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at hh
  have hg : ∑ x, grad d f x = 0 := by
    unfold Blur.grad;rw [sum_sub_distrib];exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight a) f)
  let z := (axis ((0:Site L),d):ℝ)
  have he (x : Site L) : region f v (x,d) = grad d f x*(v x-v (x+a)-z) := rfl
  have ht (x : Site L) : grad d (grad d f) (x-a) = grad d f x - grad d f (x-a) := by
    rw [Blur.grad,show x-a+unitStep L d=x from sub_add_cancel x a]
  simp only [a] at ht hh he
  simp only [he,ht,mul_sub,sub_mul,sum_sub_distrib,← Finset.sum_mul _ _ z,hg,zero_mul,sub_zero,hh]

theorem region_sum (f v : Site L → ℝ) : ∑ e, region f v e = lap f ⬝ᵥ v := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [dotProduct,lap,Finset.sum_mul]
  conv => rhs;rw [sum_comm]
  exact sum_congr rfl fun d _ => by_direction f v d

theorem lap_bound (μ : Mesh L) (f v : Site L → ℝ) :
    μ.d * |∑ e, region f v e| ≤ ∑ x, |lap f x| * (μ.d*|v x|) := by
  rw [region_sum,dotProduct]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) μ.nn).trans_eq
  simp only [Finset.mul_sum,abs_mul,mul_left_comm μ.d]

end Dyson.Static
