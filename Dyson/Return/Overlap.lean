module
public import Dyson.Return.Square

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

theorem one_row (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x y : Site L) :
    course μ B r x y ≤ 1 := by
  apply le_trans _ (course_sum μ B r x).le
  exact single_le_sum (f:=course μ B r x) (fun _ _ => course_pos ..) (mem_univ y)

theorem meet (h : p ≤ course μ B r y x) (hp : 0 < p) (i : Site L) (w : Story L) :
    Over (course μ B r i x*p^2) (course μ B (r++w)) i y := by
  have hi := course_pos μ B r i x
  have he := h.trans (one_row ..)
  have hh : p^2 ≤ p := by nlinarith
  exact Over.join (i:=x) (mul_le_of_le_one_right hi (hh.trans he))
    ((mul_le_of_le_one_left (sq_nonneg p) (one_row ..)).trans (hh.trans h)) (by positivity) w

theorem diff (T : World C) {l l' : Story T.L} {a : T.Law} {i j x : T.Point} (he : a.1 = l++l')
    (hp : 0 < p) (h : p ≤ course T.mesh a.2 l j x) :
    √(course T.mesh a.2 l i x)*|T.F a i-T.F a j| ≤
    2*(energy T (a,i)+energy T (a,j))/p := by
  have ht := meet h hp i l'
  rw [← he] at ht
  have hm := ht.diff (T.F a)
  have hi := pos_energy T (a,i)
  have hj := pos_energy T (a,j)
  have hv (y : T.Point) : energy T (a,y)^2 = row T.mesh a.2 a.1 (T.F a) y :=
    sq_sqrt (energy_nn ..)
  rw [le_div_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_abs,sq_sqrt (course_pos ..),mul_pow,add_sq,hv,hv]
  linarith only [hm,mul_nonneg hi hj,row_nn T.mesh a.2 a.1 (T.F a) i,
    row_nn T.mesh a.2 a.1 (T.F a) j]

theorem guard_dist {T : World C} (a : T.Law) (x i : T.Point) :
    energy T (a,i) ≤ distPower x i 15*guardAt T (a,x) := by
  apply (guard_energy (within ..)).trans
  apply mul_le_mul_of_nonneg_right _ (guard_nn ..)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by decide : 6 ≤ 15)

theorem dist_ge (x i : Site L) (n : ℕ) : 1 ≤ distPower x i n :=
  one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem dist_mono (h : Near x y R) (n : ℕ) :
    distPower x y n ≤ (1+(R:ℝ))^n := by
  unfold distPower;gcongr;exact steps_le h

theorem close_hole (hi : x ∉ travel B r) (he : course μ B r y x ≠ 0) : y ∉ B := by
  intro hy
  rw [on_marks μ _ _ hy] at he
  by_cases h : dest r y = x
  · exact hi (h ▸ mem_travel.mpr hy)
  simp [Ledger.one,h] at he

end Dyson.Return
