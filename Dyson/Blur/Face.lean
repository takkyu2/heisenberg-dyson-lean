module
public import Dyson.Blur.Box

@[expose] public section
noncomputable section
namespace Dyson.Blur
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
open Dyson.Patch (Ordinary budget center budget_nn chargeFee charge_nn)
open Dyson.Core.Shelter (extend boxAvg)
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

def grad (d : Fin 3) (f : Site L → ℝ) (x : Site L) :=
  f (x+unitStep L d)-f x

theorem grad_mean (d : Fin 3) (M : ℕ) [NeZero M] (f : Site L → ℝ) :
    grad d (mean M f) = mean M (grad d f) := by
  funext x;unfold grad mean
  simp only [← sub_div,← Finset.sum_sub_distrib,add_right_comm x (unitStep L d)]

theorem east (x : Site L) (d : Fin 3) : Near x (x+unitStep L d) 1 :=
  (within ..).mono (Sweeps.steps_tip (x,d))

theorem on_plane (L : ℕ) (i : Site M) (d : Fin 3) (hi : i d ≠ -1) :
    extend L (i+unitStep M d) = extend L i+unitStep L d := by
  funext j
  change Int.cast (((i+unitStep M d) j).val:ℤ) =
    (Int.cast ((i j).val:ℤ) : ZMod L)+unitStep L d j
  by_cases hj : j = d
  · subst j;simp [unitStep,next_val hi]
  simp [unitStep,hj]

theorem face (d : Fin 3) (h : ∀ y, Near x y (1+M) → |f y-t| ≤ p) :
    |grad d (mean M f) x| ≤ 2*p/M := by
  let E := Equiv.addRight (unitStep M d)
  let U : Site M → ℝ := fun i => f (x+unitStep L d+extend L i)
  let V : Site M → ℝ := fun i => f (x+extend L i)
  have hb (i : Site M) : |U i-V (E i)| ≤ (if i d = -1 then (1:ℝ) else 0)*(2*p) := by
    by_cases hi : i d = -1
    · rw [ite_eq_left hi,one_mul]
      apply (abs_sub_le _ t _).trans
      rw [abs_sub_comm t,two_mul]
      exact add_le_add (h _ ((east x d).trans (move_near ..)))
        (h _ ((move_near x (E i)).mono (by omega)))
    simp only [U,V,E,Equiv.coe_addRight,on_plane _ _ _ hi,ite_eq_right hi,zero_mul]
    rw [add_assoc,add_comm (unitStep L d),sub_self,abs_zero]
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => hb i)
  have he : (∑ i : Site M, if i d = -1 then (1:ℝ) else 0) = (M:ℝ)^2 := by
    exact_mod_cast plane_size M d
  rw [← Finset.sum_mul,he,sum_sub_distrib,Equiv.sum_comp] at hh
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  rw [grad,mean,mean,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (M:ℝ)^3)]
  apply (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (M:ℝ)^3)).trans_eq
  field_simp

end Dyson.Blur
