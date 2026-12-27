module
public import Dyson.Patch.Thin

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

def volume (s : ℝ) := (span s:ℝ)^3
theorem vol_pos (s : ℝ) : 0 < volume s := by
  have := NeZero.pos (span s);unfold volume;positivity

theorem vol_inv : Size (-(3/2)) (fun s => (volume s)⁻¹) := by
  simp only [volume,← inv_pow]
  exact (span_inv.pow 3).weaken (by norm_num)

def spread (k : ℕ) (s : ℝ) := Geometry.vol (k*radius s) / volume s
theorem spread_nn (k : ℕ) (s : ℝ) : 0 ≤ spread k s := by
  have := vol_pos s;unfold spread Geometry.vol;positivity

theorem spread_size (k : ℕ) : Size 0 (spread k) := by
  unfold spread;simp only [div_eq_mul_inv]
  exact ((vol_size (by norm_num) (near_size k)).mul vol_inv).weaken (by norm_num)

def budget (k : ℕ) (T : World C) (u : Spot T) :=
  √(around (k*radius T.s) (fun y => localEnergy T (u.1,y)) u.2 / volume T.s)

theorem budget_nn (k : ℕ) (T : World C) (u : Spot T) : 0 ≤ budget k T u := sqrt_nonneg _

theorem budget_sq (k : ℕ) (T : World C) (u : Spot T) :
    budget k T u ^ 2 * volume T.s =
    around (k*radius T.s) (fun y => localEnergy T (u.1,y)) u.2 := by
  rw [budget,sq_sqrt (div_nonneg (around_pos (fun _ => energy_nn ..) ..)
    (vol_pos _).le),div_mul_cancel₀ _ (vol_pos _).ne']

theorem budget_move (hy : Near y₁ x₁ R) (he : R+m*radius T.s ≤ k*radius T.s) :
    budget m T (a₁,x₁) ≤ budget k T (a₁,y₁) :=
  sqrt_le_sqrt (div_le_div_of_nonneg_right
    (around_mono (fun _ => energy_nn ..) hy he) (vol_pos _).le)

theorem budget_rate (k : ℕ) :
    Rate 0 (fun T : World C => T.mean fun u => budget k T u^2) := by
  apply ((Rate.of_size (spread_size k)).scale 8).computed
  · exact fun _ => Avg.ge _ fun _ => sq_nonneg _
  intro T
  rw [mul_comm 8]
  apply le_trans _ (mul_le_mul_of_nonneg_left T.test.energy (spread_nn ..))
  change _ ≤ spread k T.s * T.mean (localEnergy T)
  rw [← Avg.scale]
  apply T.compare;intro a
  simp only [← Finset.mul_sum]
  rw [← mul_le_mul_iff_left₀ (vol_pos T.s),Finset.sum_mul]
  simp only [budget_sq]
  rw [spread,mul_right_comm,div_mul_cancel₀ _ (vol_pos _).ne']
  exact sum_around (fun _ => energy_nn ..) _

end Dyson.Patch
