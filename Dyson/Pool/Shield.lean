module
public import Dyson.Pool.Meter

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

theorem cap_nn (hf : ∀ T u, 0 ≤ F T u) (T : World C) (u : Spot T) : 0 ≤ cap F T u :=
  peak_nn (f:=fun y => F T (u.1,y)) (fun _ => hf _ _) u.2

theorem cap_at (hf : ∀ T u, 0 ≤ F T u) {a : T.Law} {x y : T.Point} (h : Near x y R) :
    F T (a,y) ≤ massAt R * cap F T (a,x) :=
  peak_at (f:=fun y => F T (a,y)) (fun _ => hf _ _) h

theorem cap_above (hf : ∀ T u, 0 ≤ F T u) (T : World C) (u : Spot T) :
    F T u ≤ cap F T u := by
  simpa only [massAt,Nat.cast_zero,add_zero,one_pow,one_mul] using
    cap_at (a:=u.1) (T:=T) hf (Near.self u.2 0)

theorem cap_rate (hf : ∀ T u, 0 ≤ F T u) (h : Rate p (fun T => T.mean fun u => F T u^2)) :
    Rate p (fun T => T.mean fun u => cap F T u^2) :=
  (h.scale 16).computed (fun _ => Avg.ge _ fun _ => sq_nonneg _) fun T =>
    mean_cap F T (by decide) (hf T)

theorem pos_energy (T : World C) (u : Spot T) : 0 ≤ energy T u := sqrt_nonneg _

theorem local_grad {a : T.Law} {x y : T.Point} (hn : Near x y 1) :
    |raised T (a,x)-raised T (a,y)| ≤ meter T (a,x)*cap energy T (a,x) := by
  have h1 := stock_meter.nn T (a,x)
  have h2 := cap_nn pos_energy T (a,x)
  by_cases hv : Valid T.g a
  · apply (T.shape.gradient hv hn (T.F a)).trans
    rw [meter_eq (u:=(a,x)) hv,mul_assoc,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold Geometry.vol;positivity)
    apply mul_le_mul_of_nonneg_left _ (Link.charge_nn _)
    apply area (row_nn _ _ _ _) _ (mul_nonneg (mass_pos _).le h2)
    intro i hi;exact cap_at pos_energy hi
  have he : ∀ i, raised T (a,i) = 0 := by
    intro i;unfold raised Link.ext;rw [T.test.masked a hv];rfl
  rw [he,he,sub_self,abs_zero]
  exact mul_nonneg h1 h2

def factorAt (T : World C) (u : Spot T) := 1+cap meter T u
def basic (T : World C) (u : Spot T) := cap (cap energy) T u
def guardAt (T : World C) (u : Spot T) := factorAt T u * basic T u

theorem stock_factor : Stock (factorAt (C:=C)) := (Stock.const zero_le_one).add stock_meter.cap

theorem basic_rate : Rate 0 (fun T : World C => T.mean fun u => basic T u^2) :=
  cap_rate (cap_nn pos_energy) (cap_rate pos_energy energy_rate)

theorem basic_nn (T : World C) (u : Spot T) : 0 ≤ basic T u :=
  cap_nn (cap_nn pos_energy) T u

theorem guard_nn (T : World C) (u : Spot T) : 0 ≤ guardAt T u :=
  mul_nonneg (stock_factor.nn ..) (basic_nn ..)

theorem guard_energy {a : T.Law} {x y : T.Point} (hn : Near x y R) :
    energy T (a,y) ≤ massAt R * guardAt T (a,x) := by
  apply (cap_at pos_energy hn (a:=a) (T:=T)).trans
  apply mul_le_mul_of_nonneg_left _ (mass_pos _).le
  exact (cap_above (cap_nn pos_energy) T (a,x)).trans
    (le_mul_of_one_le_left (basic_nn ..) (le_add_of_nonneg_right (stock_meter.cap.nn ..)))

end Dyson.Pool
