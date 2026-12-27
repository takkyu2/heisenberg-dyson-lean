module
public import Dyson.Patch.Choice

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

def reach (s : ℝ) := 9*(radius s:ℝ)/span s+1
theorem reach_pos (s : ℝ) : 0 < reach s := by unfold reach;positivity
theorem reach_size : Size 0 reach := by
  unfold reach;simp only [div_eq_mul_inv]
  exact (((Size.const 9).mul radius_size).mul span_inv).weaken (by norm_num : _ ≤ (0:ℝ))
    |>.sum (Size.const 1)

def lengthFee (s : ℝ) := 4+4*reach s
theorem length_pos (s : ℝ) : 0 < lengthFee s := by
  have := reach_pos s;unfold lengthFee;positivity
theorem length_size : Size 0 lengthFee :=
  (Size.const _).sum ((Size.const _).prod reach_size)

theorem center_all (h : Ordinary 10 T a₁ x₁) (hy : Near x₁ y₁ (9*radius T.s)) :
    |center T a₁ x₁-center T a₁ y₁| ≤ 4*reach T.s*budget 10 T (a₁,x₁) := by
  let r := 9*(radius T.s:ℝ)/span T.s
  have he : 9*radius T.s ≤ ⌈r⌉₊ * span T.s := by
    have hn : (0:ℝ) < span T.s := Nat.cast_pos.mpr (NeZero.pos _)
    exact_mod_cast (div_le_iff₀ hn).mp (Nat.le_ceil r)
  apply (center_chain h hy (hy.mono he)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (by unfold r;positivity : 0 ≤ r)).le (by norm_num)) (budget_nn ..)

theorem hole_estimate (h : Ordinary 10 T a₁ x₁) (hy : Near x₁ y₁ (9*radius T.s))
    (hi : y₁ ∉ a₁.2) :
    |T.F a₁ y₁-center T a₁ x₁| ≤
      4*energy T (a₁,y₁)+lengthFee T.s*budget 10 T (a₁,x₁) := by
  have hr := T.control.room
  obtain ⟨ha,hb,hc⟩ := node_spec h hy
  have ho := T.shape.share h.valid.1 h.under (hy.mono (by omega))
    ((hy.trans ha).mono (by omega)) hi hb (ha.mono (by omega))
  let E := energy T (a₁,y₁)
  let V := budget 10 T (a₁,x₁)
  have he : 0 ≤ E := pos_energy ..
  have hv : 0 ≤ V := budget_nn ..
  have hm : localEnergy T (a₁,y₁) ≤ (E+V)^2 := by
    have hh : E^2 = localEnergy T (a₁,y₁) := sq_sqrt (energy_nn ..)
    rw [← hh];gcongr;exact le_add_of_nonneg_right hv
  have hk : localEnergy T (a₁,node T a₁ y₁) ≤ (E+V)^2 :=
    hc.trans (pow_le_pow_left₀ hv (le_add_of_nonneg_left he) _)
  have ht := ho.inside hm hk
  rw [sqrt_sq (add_nonneg he hv)] at ht
  apply (abs_sub_le _ (center T a₁ y₁) _).trans
  rw [abs_sub_comm (center T a₁ y₁)]
  apply (add_le_add ht (center_all h hy)).trans_eq
  unfold E V lengthFee;ring

end Dyson.Patch
