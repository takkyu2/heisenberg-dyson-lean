module
public import Dyson.Pool.Peak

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

def speed (T : World C) (u : Spot T) := Speed.bound T.mesh u.1.1 u.2
def reverseSpeed (T : World C) (u : Spot T) := Speed.bound T.mesh u.1.1.reverse u.2
def depthFee (T : World C) (u : Spot T) := Link.fee T.g u.1 u.2
def localEnergy (T : World C) (u : Spot T) := row T.mesh u.1.2 u.1.1 (T.F u.1) u.2
def energy (T : World C) (u : Spot T) := √(localEnergy T u)
def backward (T : World C) (u : Spot T) := row T.mesh u.1.2 u.1.1.reverse (T.F u.1) u.2
def raised (T : World C) (u : Spot T) := Link.ext T.g u.1 (T.F u.1) u.2

theorem stock_speed : Stock (speed (C:=C)) where
  nn _ _ := Speed.bound_nn ..
  moment n := by
    apply (((Poly.time.scale 972).pow n).add (Poly.const ((2*(n:ℝ))^n))).computed
    · exact fun T => Avg.ge _ fun _ => pow_nonneg (Speed.bound_nn ..) _
    intro T;apply T.uniform;intro x
    have h := Speed.bill T.shape.regular.clean.slow T.hh (T.g.n+T.g.n) x n
    rw [T.g.length] at h
    unfold speed;rw [Census.forget_lot T.g T.hh (fun r => Speed.bound T.mesh r x^n)]
    exact h

theorem stock_reverse : Stock (reverseSpeed (C:=C)) where
  nn _ _ := Speed.bound_nn ..
  moment n := by
    apply (stock_speed.moment n).congr
    intro T;rw [T.site,T.site];congr 1;funext x
    exact (Rotation.reflect T.mesh _ T.hh (fun a => Speed.bound T.mesh a.1 x^n)).symm

theorem stock_fee : Stock (depthFee (C:=C)) where
  nn _ _ := fee_nn ..
  moment n := by
    by_cases hn : n = 0
    · simpa only [hn,pow_zero,Avg.const] using (Poly.const (C:=C) 1)
    apply (((Poly.of_size width_size).pow n).mul (Poly.const (Extension.budget 0 n))).computed
    · exact fun T => Avg.ge _ fun _ => pow_nonneg (fee_nn ..) _
    intro T;apply T.uniform;intro x;exact T.shape.power x hn

theorem energy_nn (T : World C) (u : Spot T) : 0 ≤ localEnergy T u := row_nn ..
theorem energy_mean (T : World C) : T.mean (localEnergy T) ≤ 8 := T.test.energy

theorem energy_sq (T : World C) : T.mean (fun u => energy T u^2) ≤ 8 := by
  simp only [energy,sq_sqrt (energy_nn ..)]
  exact energy_mean T

theorem backward_mean (T : World C) : T.mean (backward T) ≤ 8 := by
  apply le_trans _ (energy_mean T)
  rw [T.law,T.law]
  apply div_le_div_of_nonneg_right _ (Gas.vol_pos _).le
  apply play_mono;intro r _ B hb
  have ht := row_rev T.mesh B r (T.F (r,B))
  rw [hb] at ht;exact ht.le

theorem energy_rate : Rate 0 (fun T : World C => T.mean fun u => energy T u^2) :=
  (Rate.const 8).computed (fun _ => Avg.ge _ fun _ => sq_nonneg _) energy_sq

theorem back_rate : Rate 0 (fun T : World C => T.mean (backward T)) :=
  (Rate.const 8).computed (fun _ => Avg.ge _ fun _ => row_nn ..) backward_mean

end Dyson.Pool
