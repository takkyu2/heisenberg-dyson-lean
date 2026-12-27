module
public import Dyson.Scales.Triple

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

def field (T : World C) (u : Spot T) := middle T u.1 u.2
def step (d : Fin 3) (T : World C) := shift (unitStep T.L d) (field T)-field T

def cheap (s : ℝ) := 2*Patch.chargeFee s*(span s:ℝ)⁻¹
theorem cheap_nn (s : ℝ) : 0 ≤ cheap s := by
  have := Patch.charge_nn s;unfold cheap;positivity
theorem cheap_size : Size (-(1/2)) cheap :=
  (((Size.const _).prod Patch.charge_size).mul span_inv).weaken (by norm_num)

def expensive (T : World C) (u : Spot T) :=
  2*Blur.fee T.s*(span T.s:ℝ)⁻¹*factorAt T u
theorem expensive_stored : Stock (expensive (C:=C)) := by
  have h := ((Size.const 2).mul Blur.fee_size).mul span_inv
  exact (Stock.uniform (Pool.Poly.of_size h) fun T => by have := Blur.fee_nn T.s;positivity).mul
    stock_factor

def exception (T : World C) (u : Spot T) :=
  Ledger.one (¬ Ordinary 10 T u.1 u.2)*expensive T u

theorem exception_four : Swift (fun T : World C => high T (exception T)) :=
  ((Patch.rare_ordinary 10).mom expensive_stored 4 (by decide)).root.root

theorem pointwise (T : World C) (d : Fin 3) (u : Spot T) :
    |step d T u| ≤ cheap T.s*budget 10 T u+exception T u*basic T u := by
  obtain ⟨a,x⟩ := u
  change |Blur.grad d (middle T a) x| ≤ _
  by_cases h : Ordinary 10 T a x
  · apply ((Blur.common_range h).first (Near.self ..) d).trans_eq
    simp only [cheap,exception,Ledger.one,h,not_true_eq_false,ite_false,zero_mul,add_zero,common]
    ring
  apply le_add_of_nonneg_of_le (mul_nonneg (cheap_nn _) (budget_nn ..))
  apply ((Blur.all_range T a x).first (Near.self ..) d).trans_eq
  simp only [exception,Ledger.one,h,not_false_eq_true,ite_true,one_mul,expensive,guardAt]
  ring

end Dyson.Scales
