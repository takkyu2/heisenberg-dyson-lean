module
public import Dyson.Return.Island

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
open Dyson.Grain (increment)
open Dyson.Cuts (cuts)
open Dyson.Flood (strike)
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

def mask (B : Finset (Site L)) (f : Site L → ℝ) (x : Site L) :=
  if x ∈ B then 0 else f x

def adjust (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f : Site L → ℝ) :=
  wind μ B r + course μ B r *ᵥ mask (travel B r) f - mask B f

theorem adjust_join (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) (f : Site L → ℝ) :
    adjust μ B (r++w) f =
      adjust μ B r f + course μ B r *ᵥ adjust μ (travel B r) w f := by
  rw [adjust,adjust,adjust,Drag.wind_join,Flood.join,travel_join,mulVec_sub,mulVec_add,mulVec_mulVec]
  abel

@[simp] theorem adjust_nil (μ : Mesh L) (B : Finset (Site L)) (f : Site L → ℝ) :
    adjust μ B [] f = 0 := by simp [adjust]

def changeAt (f : Site L → ℝ) (c : Tick L) (x : Site L) :=
  increment c x+f (Gas.swap c x)-f x

theorem adjust_tick (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (f : Site L → ℝ)
    (x : Site L) :
    adjust μ B [c] f x = if x ∈ B then 0 else
      μ.atom fun e => changeAt f (repl B c e) x := by
  have he (e : Tick L) : Gas.swap (repl B c e) x ∈ send B c ↔ x ∈ B := by
    simpa only [send_repl] using (mem_send (c:=repl B c e) (B:=B) (i:=x))
  rw [adjust,Pi.sub_apply,Pi.add_apply,Drag.wind_one,Flood.front,empty,mul_one,
    travel_front,travel_nil,mulVec,dotProduct,gate_eval]
  by_cases hx : x ∈ B <;>
    simp [mask,he,hx,Drag.pulse,changeAt,Avg.add,Avg.sub,Avg.const]

theorem adjust_split (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (f v : Site L → ℝ) :
    v ⬝ᵥ adjust μ B r f =
    ∑ x, cuts r fun l c _ => ((course μ B l)ᵀ *ᵥ v) x * adjust μ (travel B l) [c] f x := by
  rw [← Cuts.sum_over r univ (fun x l c _ =>
    ((course μ B l)ᵀ *ᵥ v) x * adjust μ (travel B l) [c] f x)]
  have ht := Cuts.telescope r (fun l _ => v ⬝ᵥ adjust μ B l f)
  rw [adjust_nil,dotProduct_zero,sub_zero] at ht
  rw [← ht]
  apply Cuts.congr;intro l c _ _
  rw [adjust_join,dotProduct_add,add_sub_cancel_left,dotProduct_mulVec,← mulVec_transpose]
  rfl

end Dyson.Return
