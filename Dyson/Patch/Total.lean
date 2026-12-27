module
public import Dyson.Patch.Sum

@[expose] public section
noncomputable section
namespace Dyson.Patch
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

def chargeFee (s : ℝ) := (1+Growth.factor s)*rawFee s
theorem charge_size : Size 0 chargeFee :=
  ((Size.const _).sum factor_size).prod raw_size
theorem charge_nn (s : ℝ) : 0 ≤ chargeFee s :=
  mul_nonneg (add_nonneg zero_le_one (factor_nn _)) (raw_nn _)

theorem holes_total (h : Ordinary 10 T a₁ x₁) :
    ∑ y ∈ ball x₁ (9*radius T.s) \ a₁.2, |T.F a₁ y-center T a₁ x₁| ≤
    rawFee T.s*volume T.s*budget 10 T (a₁,x₁) := by
  apply le_trans _ (total_cost T a₁ x₁)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s:=ball x₁ (9*radius T.s)) (t:=a₁.2)) (fun _ _ _ => range_nn ..))
  exact sum_le_sum fun y hy => hole_estimate h (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2

theorem raised_total (h : Ordinary 10 T a₁ x₁) :
    ∑ y ∈ ball x₁ (8*radius T.s), |raised T (a₁,y)-center T a₁ x₁| ≤
    chargeFee T.s*volume T.s*budget 10 T (a₁,x₁) := by
  let A := ball x₁ (8*radius T.s)
  let B := a₁.2
  let D := ball x₁ (9*radius T.s) \ B
  let f := fun y => |T.F a₁ y-center T a₁ x₁|
  have hh : ∑ y ∈ D, f y ≤ _ := holes_total h
  have hn := T.control.room
  have he (y) (hy : y ∈ A) : raised T (a₁,y) = T.F a₁ (fill T.s B y) :=
    ext_post (h.near y ((mem_ball.mp hy).mono (by omega))).1 _
  have hc : ((A ∩ B).card:ℝ) ≤ Growth.factor T.s := by
    apply le_trans _ h.under.group.few;apply Nat.cast_le.mpr;apply card_le_card
    exact inter_subset_inter (ball_mono x₁ (by omega)) Subset.rfl
  have ht : A \ (A ∩ B) = A \ B := by ext y;simp
  rw [← sum_sdiff (inter_subset_left (s₁:=A) (s₂:=B)),ht,chargeFee,
    mul_assoc (1+_),mul_assoc (1+_),add_mul,one_mul]
  apply add_le_add
  · apply le_trans _ hh
    have hd : A \ B ⊆ D := sdiff_subset_sdiff (ball_mono x₁ (by omega)) Subset.rfl
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => abs_nonneg _))
    apply sum_le_sum;intro y hy
    rw [he y (mem_sdiff.mp hy).1,fill_free _ (mem_sdiff.mp hy).2]
  apply le_trans _ (mul_le_mul hc hh (sum_nonneg fun _ _ => abs_nonneg _) (factor_nn _))
  rw [← nsmul_eq_mul,← sum_const];apply sum_le_sum;intro y hy
  have hy' := (mem_inter.mp hy).1
  rw [he _ hy']
  apply single_le_sum (f:=f) (fun _ _ => abs_nonneg _)
  exact mem_sdiff.mpr ⟨((mem_ball.mp hy').trans (fill_near T.s B y)).mono (by omega),
    T.shape.fill_good h.valid.1 (h.near y ((mem_ball.mp hy').mono (by omega))).2⟩

end Dyson.Patch
