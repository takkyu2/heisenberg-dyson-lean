module
public import Dyson.Scales.Measure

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

def topCost (T : World C) :=
  high T (outer T)*norm T (basic T)*√(√(fourth T.s))+
  high T (massScale T)*4*√(√(fourth T.s))

theorem top_nn (T : World C) : 0 ≤ topCost T := by unfold topCost high norm;positivity

theorem top_stored : Pool.Poly (topCost (C:=C)) := by
  have hF := ((Rate.of_size (C:=C) fourth_size).root.root).poly
  have he := ((stock_weight.moment 4).root.root.mul basic_rate.root.poly).mul hF
  have hs := ((stock_scale.moment 4).root.root.mul (Pool.Poly.const 4)).mul hF
  exact he.add hs

theorem mass_le (T : World C) : norm T (cap magnitude T) ≤ 4*√(T.L:ℝ) := by
  have ht := mean_cap magnitude T (by decide : 2 ≠ 0) (fun u => abs_nonneg _)
  simp only [magnitude,sq_abs] at ht
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,ht.trans ?_⟩
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  norm_num
  exact T.test.size

theorem field_le (T : World C) (u : Spot T) :
    |field T u| ≤ outer T u*basic T u+massScale T u*cap magnitude T u := by
  have ht := (Blur.all_range T u.1 u.2).mid (Near.self ..)
  apply le_trans _ (add_le_add
    (show |field T u-raised T u| ≤ outer T u*basic T u by
      rw [outer,mul_assoc];exact ht) (raised_le T u))
  simpa only [sub_zero] using abs_sub_le (field T u) (raised T u) 0

theorem field_dual (T : World C) : Dual T (field T) (topCost T*√(T.L:ℝ)) := by
  intro J h
  have hv : 1 ≤ √(T.L:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le)
  apply (Avg.abs_le ..).trans
  apply le_trans (b:=T.mean fun u =>
    (outer T u*basic T u+massScale T u*cap magnitude T u)*|J u|)
  · apply Avg.mono;intro u;rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (field_le ..) (abs_nonneg _)
  simp only [add_mul,Avg.add,topCost]
  apply add_le_add
  · exact (triple h _ _).trans (le_mul_of_one_le_right
      (by unfold norm high;positivity) hv)
  apply (triple h _ _).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass_le T) (high_nn ..)) (sqrt_nonneg _)).trans_eq
  ring

end Dyson.Scales
