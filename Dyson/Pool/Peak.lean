module
public import Dyson.Pool.Decay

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

def peak (f : Site L → ℝ) (x : Site L) :=
  univ.sup' univ_nonempty (fun y => weight x y * f y)

theorem peak_here (f : Site L → ℝ) (x y : Site L) : weight x y * f y ≤ peak f x :=
  le_sup' (f:=fun y => weight x y * f y) (mem_univ _)

theorem peak_nn (hf : ∀ y, 0 ≤ f y) (x : Site L) : 0 ≤ peak f x :=
  (mul_nonneg (weight_pos x x).le (hf x)).trans (peak_here ..)

theorem peak_at (hf : ∀ y, 0 ≤ f y) (h : Near x y R) :
    f y ≤ massAt R * peak f x := by
  have hm : massAt (steps x y) ≤ massAt R := by
    unfold massAt;gcongr;exact steps_le h
  have hv := peak_here f x y
  rw [weight,one_div,inv_mul_le_iff₀ (mass_pos _)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hm (peak_nn hf _))

theorem peak_sum (hf : ∀ y, 0 ≤ f y) (hn : n ≠ 0) :
    ∑ x, peak f x ^ n ≤ 16 * ∑ x, f x ^ n := by
  apply le_trans (b:=∑ x, ∑ y, weight x y * f y^n)
  · apply sum_le_sum;intro x _
    obtain ⟨i,_,he⟩ := exists_mem_eq_sup' univ_nonempty (fun y => weight x y * f y)
    rw [peak,he,mul_pow]
    apply le_trans _ (single_le_sum (f:=fun y => weight x y * f y^n)
      (fun y _ => mul_nonneg (weight_pos ..).le (pow_nonneg (hf y) n)) (mem_univ i))
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (weight_pos ..).le (weight_le ..) hn)
      (pow_nonneg (hf i) n)
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum;intro y _
  rw [← Finset.sum_mul]
  have he : ∑ x, weight x y ≤ 16 := by simp_rw [fun x => weight_symm x y];exact sum_weight _
  exact mul_le_mul_of_nonneg_right he (pow_nonneg (hf y) _)

def cap (F : Local C) : Local C := fun T u => peak (fun y => F T (u.1,y)) u.2

theorem mean_cap (F : Local C) (T : World C) (hn : n ≠ 0) (hf : ∀ u, 0 ≤ F T u) :
    T.mean (fun u => cap F T u ^ n) ≤ 16*T.mean (fun u => F T u ^ n) := by
  rw [← Avg.scale];apply T.compare;intro a
  rw [← Finset.mul_sum];exact peak_sum (L:=T.L) (f:=fun y => F T (a,y)) (fun y => hf (a,y)) hn

theorem Stock.cap (h : Stock F) : Stock (Pool.cap F) where
  nn T u := peak_nn (f:=fun y => F T (u.1,y)) (fun y => h.nn T (u.1,y)) u.2
  moment n := by
    by_cases hn : n = 0
    · simpa only [hn,pow_zero,Avg.const] using (Poly.const (C:=C) 1)
    exact ((h.moment n).scale 16).computed (fun T => Avg.ge _ fun u =>
      pow_nonneg (peak_nn (f:=fun y => F T (u.1,y)) (fun y => h.nn T (u.1,y)) u.2) n) fun T => mean_cap F T hn (h.nn T)

end Dyson.Pool
