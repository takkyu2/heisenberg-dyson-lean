module
public import Dyson.Static.Tick

@[expose] public section
noncomputable section
namespace Dyson.Static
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
open Dyson.Patch (Ordinary budget budget_nn budget_rate)
open Dyson.Census (Piece patch influence influence_nn tiny_nn effect)
open Dyson.Growth (tiny small)
open Dyson.Return (hits stock_hits)
open Dyson.Land (duration duration_nn)
open Dyson.Blur (grad smooth)
open Dyson.Core.Shelter (net free)
open Dyson.Contact (stream tape)
open Dyson.Flow (share share_rate share_nn incidence count latter totalAt)
open Dyson.Core.Ledger (one_nn)
open Dyson.Land (duration)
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
variable {l₁ l₂ l₃ : Story L} {Z : Finset (Site L)}
variable {d₁ d₂ : Fin 3} {l₄ : Story T.L} {U : Site L → ℝ} {A : Edge L → ℝ}

def drive (B : Finset (Site L)) (f : Site L → ℝ) (e : Edge L) :=
  (axis e:ℝ)*f e.1*net B (e,true)
def current (B : Finset (Site L)) (f : Site L → ℝ) : Tick L → ℝ
  | none => 0
  | some e => drive B f e

def region (f v : Site L → ℝ) (e : Edge L) :=
  (f (tip e)-f e.1)*(v e.1-v (tip e)-axis e)

def amount (f v : Site L → ℝ) (e : Edge L) :=
  |f (tip e)-f e.1| * (1+|v e.1|+|v (tip e)|)

theorem axis_le (e : Edge L) : |(axis e:ℝ)| ≤ 1 := by
  unfold axis;split <;> norm_num

theorem amount_nn (f v : Site L → ℝ) (e : Edge L) : 0 ≤ amount f v e :=
  mul_nonneg (abs_nonneg _) (by positivity)

theorem algebra (B : Finset (Site L)) (f v : Site L → ℝ) (e : Edge L) :
    |change B f v e-drive B f e| ≤ amount f v e := by
  have he : change B f v e - drive B f e =
      (f (tip e)-f e.1)*(v e.1-v (tip e)-axis e * Shelter.free B (tip e)) := by
    simp [change,drive,net,Sweeps.fired];ring
  have hh : |(axis e:ℝ)*Shelter.free B (tip e)| ≤ 1 := by
    unfold Shelter.free;split
    · simp
    rw [mul_one];exact axis_le _
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    ((add_le_add (abs_sub ..) hh).trans_eq (by ring))) (abs_nonneg _)

theorem natural (hf : Free B e) (f v : Site L → ℝ) :
    change B f v e = region f v e ∧ drive B f e = 0 := by
  simp [change,region,drive,net,Shelter.free,hf.1,hf.2]
  ring

theorem region_le (f v : Site L → ℝ) (e : Edge L) : |region f v e| ≤ amount f v e := by
  rw [region,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    ((add_le_add (abs_sub ..) (axis_le _)).trans_eq (by ring))) (abs_nonneg _)

theorem current_quiet (h : seen B c = none) (f : Site L → ℝ) : current B f c = 0 := by
  cases c with
  | none => rfl
  | some e =>
    rw [seen] at h
    split at h
    · exact (natural (by assumption : Free B e) f f).2
    contradiction

end Dyson.Static
