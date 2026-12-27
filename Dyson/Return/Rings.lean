module
public import Dyson.Return.Bill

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

def rings (r : Story L) (x : Site L) := cuts r fun _ c _ => strike c x

theorem rings_pos (r : Story L) (x : Site L) : 0 ≤ rings r x :=
  Cuts.nonneg fun _ _ _ _ => strike_nn ..

theorem rings_exp (r : Story L) (x : Site L) : exp (rings r x) ≤ Alarm.bet 9 x r := by
  induction r with
  | nil => simp [rings,Alarm.bet]
  | cons c r ih =>
    change exp (strike c x+rings r x) ≤ (1+9*strike c x)*Alarm.bet 9 x r
    rw [exp_add]
    apply mul_le_mul _ ih (exp_pos _).le (by have := strike_nn c x;positivity)
    by_cases he : strike c x = 0
    · simp [he]
    exact (exp_le_exp.mpr (Cuts.strike_le ..)).trans
      (Reservoir.e2.trans (by linarith [Alarm.strike_ge he]))

theorem ring_bound (T : World C) (x : T.Point) :
    T.g.lot T.hh (fun a => exp (rings a.1 x)) ≤ exp (432*T.s) := by
  have ha : Bridge.Apart 1 {x} := by simp [Bridge.Apart]
  have ht := Alarm.bets_avg T.shape.regular.clean.slow T.hh ha
    (by norm_num : (0:ℝ) ≤ 9) (le_refl (T.g.n+T.g.n))
  rw [T.g.length,card_singleton,pow_one,show 9*(48*T.s)=432*T.s by ring] at ht
  apply le_trans _ ht
  apply play_mono;intro r hr B _
  simpa [Alarm.bets,List.take_of_length_le (le_of_eq hr)] using rings_exp r x

def hits (T : World C) (u : Spot T) := rings u.1.1 u.2
theorem stock_hits : Stock (hits (C:=C)) where
  nn _ _ := rings_pos ..
  moment n := by
    apply (((Pool.Poly.time.scale 864).pow n).add (Pool.Poly.const ((2*(n:ℝ))^n))).computed
    · exact fun T => Avg.ge _ fun _ => pow_nonneg (rings_pos ..) _
    intro T;apply T.uniform;intro x
    have hs := T.control.base.big
    have hp : 0 ≤ 432*T.s := by linarith
    apply le_trans (T.g.lot T.hh |>.mono fun a =>
      Speed.power_cost (rings_pos a.1 x) hp n)
    rw [Avg.add,Avg.const,Avg.scale,show 2*(432*T.s)=864*T.s by ring]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_left (ring_bound T x) (by positivity)).trans_eq
    rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem constant (r : Story L) (t : ℝ) :
    cuts r (fun _ _ _ => t) = r.length*t := by
  induction r with
  | nil => simp
  | cons c r ih => rw [cuts,ih,List.length_cons];push_cast;ring

end Dyson.Return
