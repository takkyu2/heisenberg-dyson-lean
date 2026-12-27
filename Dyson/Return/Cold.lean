module
public import Dyson.Return.Flight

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

def outside (x : Site L) (d : ℕ) := univ \ ball x (d-1)

theorem outside_iff : y ∈ outside x d ↔ ¬Near x y (d-1) := by simp [outside,mem_ball]

theorem partition (x : Site L) (d : ℕ) (f : Site L → ℝ) :
    ∑ y ∈ ball x (d-1), f y + ∑ y ∈ outside x d, f y = ∑ y, f y :=
  Finset.sum_add_sum_compl _ _

def blip (s : ℝ) := exp (-(width s:ℝ)/2)
theorem blip_pos (s : ℝ) : 0 < blip s := exp_pos _

theorem blip_half (hs : Base s) : blip s ≤ 1/2 := by
  have hw : (100:ℝ) ≤ width s := by exact_mod_cast hs.wide
  rw [blip,neg_div,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (width s/2:ℝ)])

theorem blip_fast : Fast blip := by
  apply Growth.dust_fast.mono
  filter_upwards [Growth.gauge_size.bound (by norm_num : (0:ℝ)<1),eventually_ge_atTop (0:ℝ)]
    with s hg hs
  rw [rpow_one] at hg
  rw [blip,dust,abs_of_pos (exp_pos _),exp_le_exp,Ramp.width]
  linarith [Nat.le_ceil (65536*s)]

theorem cold_exit (hs : Base s) (hx : boost μ (ball x (width s)) r x ≤ exp (width s/16:ℝ))
    (B : Finset (Site L)) :
    ∑ y ∈ outside x (width s), course μ B r x y ≤ blip s := by
  have he := hs.wide
  have hp : 1 ≤ width s := by omega
  have hh : (100:ℝ) ≤ width s := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ (exp_pos ((width s:ℝ)-1))
  rw [Finset.sum_mul]
  apply le_trans (b:=∑ y ∈ outside x (width s), course μ B r x y * exp (capped (width s) x y))
  · apply sum_le_sum;intro y hy
    have hu : width s ≤ steps x y := by
      have hn := outside_iff.mp hy
      by_contra! hl;exact hn ((within ..).mono (by omega))
    rw [capped,min_eq_left (Nat.cast_le.mpr hu)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (course_pos ..)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    mul_nonneg (course_pos ..) (exp_pos _).le)
  apply ((cropped ..).trans hx).trans
  rw [blip,← exp_add,exp_le_exp];linarith

def lump (s : ℝ) := 1/(2*Geometry.vol (width s-1))

theorem lump_pos (s : ℝ) : 0 < lump s := by unfold lump Geometry.vol;positivity

theorem inner (hs : Base s) (hx : ∑ y ∈ outside x (width s), course μ B r x y ≤ blip s) :
    ∃ y, Near x y (width s-1) ∧ lump s ≤ course μ B r x y := by
  by_contra! hu
  have h1 : (ball x (width s-1)).Nonempty := ⟨_,Near.self x _⟩
  have he := sum_lt_sum_of_nonempty h1 (fun y hy => hu y hy)
  rw [sum_const,nsmul_eq_mul] at he
  have hf := he.trans_le (mul_le_mul_of_nonneg_right (card_ball _ _) (lump_pos s).le)
  have ht : Geometry.vol (width s-1)*lump s = 1/2 := by
    have hv := Geometry.vol_pos (width s-1);unfold lump;field_simp
  have hg := partition x (width s) (course μ B r x)
  rw [course_sum] at hg
  linarith [blip_half hs]

end Dyson.Return
