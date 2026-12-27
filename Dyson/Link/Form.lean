module
public import Dyson.Ramp.Posts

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

def sqRow (U : M (Site L)) (f : Site L → ℝ) (x : Site L) :=
  ∑ y, U x y * (f x-f y)^2

def row (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :=
  sqRow (course μ B r)

theorem row_nn (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ)
    (x : Site L) : 0 ≤ row μ B r f x :=
  sum_nonneg fun _ _ => mul_nonneg (course_pos ..) (sq_nonneg _)

theorem row_eq (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ)
    (x : Site L) : row μ B r f x =
    μ.run r.length (fun w => (f x-f (dest (update B r w) x))^2) :=
  course_eval μ B r x (fun y => (f x-f y)^2)

theorem row_rev (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ) :
    ∑ x, row μ (travel B r) r.reverse f x = ∑ x, row μ B r f x := by
  simp only [row,sqRow,backwards,transpose_apply]
  rw [sum_comm]
  apply sum_congr rfl;intro x _
  apply sum_congr rfl;intro y _;ring

def dir (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (z : ℝ) (f : Site L → ℝ) :=
  (1-z)*∑ x, f x ^ 2 + (z/2)*∑ x, row μ B r f x

theorem dir_rev (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (z : ℝ)
    (f : Site L → ℝ) : dir μ (travel B r) r.reverse z f = dir μ B r z f := by
  rw [dir,dir,row_rev]

theorem total (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ) :
    ∑ x, row μ B r f x = 2*(∑ x, f x^2) - 2*(f ⬝ᵥ (course μ B r *ᵥ f)) := by
  have h1 : ∑ x, ∑ y, course μ B r x y * f x ^ 2 = ∑ x, f x ^ 2 := by
    simp only [← Finset.sum_mul,course_sum,one_mul]
  have h2 : ∑ x, ∑ y, course μ B r x y * f y ^ 2 = ∑ y, f y ^ 2 := by
    rw [sum_comm];simp only [← Finset.sum_mul,column_sum,one_mul]
  rw [two_mul,← h1]
  conv => rhs;lhs;rhs;rw [h1,← h2]
  simp only [row,sqRow,mulVec,dotProduct,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dir_eq (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (z : ℝ)
    (f : Site L → ℝ) :
    dir μ B r z f = f ⬝ᵥ (f - z • (course μ B r *ᵥ f)) := by
  rw [dir,total,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have ht : f ⬝ᵥ f = ∑ x, f x^2 := by simp [dotProduct,sq]
  rw [ht];ring

theorem row_upper (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ) :
    ∑ x, row μ B r f x ≤ 4*∑ x, f x^2 := by
  have h1 : ∑ x, ∑ y, course μ B r x y * f x ^ 2 = ∑ x, f x ^ 2 := by
    simp only [← Finset.sum_mul,course_sum,one_mul]
  have h2 : ∑ x, ∑ y, course μ B r x y * f y ^ 2 = ∑ y, f y ^ 2 := by
    rw [sum_comm];simp only [← Finset.sum_mul,column_sum,one_mul]
  apply le_trans (b:=∑ x, ∑ y, course μ B r x y * (2*f x^2+2*f y^2))
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x+f y)]) (course_pos ..)
  simp only [mul_add,mul_left_comm (course μ B r _ _) 2,sum_add_distrib,← Finset.mul_sum,h1,h2]
  linarith

end Dyson.Link
