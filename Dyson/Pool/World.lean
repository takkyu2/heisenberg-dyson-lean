module
public import Dyson.Link.Trial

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
section
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {e : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v E : Site L → ℝ} {z : ℝ} {α : Type}


abbrev Field (L : ℕ) := Play L → Site L → ℝ
abbrev Location (L : ℕ) := Play L × Site L

def roots (g : Grid L s) (hh : 0 ≤ h) : Avg (Location L) :=
  (g.lot hh).bind (fun _ => pick L)

theorem roots_eq (g : Grid L s) (hh : 0 ≤ h) (F : Location L → ℝ) :
    roots g hh F = g.lot hh (fun a => ∑ x, F (a,x)) / Gas.vol L := by
  rw [← Avg.div];rfl

theorem roots_site (g : Grid L s) (hh : 0 ≤ h) (F : Location L → ℝ) :
    roots g hh F = pick L (fun x => g.lot hh (fun a => F (a,x))) := by
  simp only [roots_eq,pick_eq,Avg.sum]

theorem roots_perm (g : Grid L s) (hh : 0 ≤ h) (F : Location L → ℝ)
    (τ : Play L → Equiv.Perm (Site L)) :
    roots g hh (fun u => F (u.1,τ u.1 u.2)) = roots g hh F := by
  rw [roots_eq,roots_eq];congr 2
  funext a;exact Equiv.sum_comp (τ a) (fun x => F (a,x))

structure Test (g : Grid L s) (hh : 0 ≤ h) (F : Field L) : Prop where
  masked : ∀ a, ¬Valid g a → F a = 0
  energy : roots g hh (fun u => row g.p u.1.2 u.1.1 (F u.1) u.2) ≤ 8
  size : roots g hh (fun u => (F u.1 u.2)^2) ≤ L

structure World (C : ℝ) where
  pos : 0 < C
  s : ℝ
  h : ℝ
  hh : 0 ≤ h
  k : ℕ
  g : Grid (Core.side k) s
  sample : Sample g hh C
  far : (Core.side k:ℝ)⁻¹ ≤ dust s
  F : Field (Core.side k)
  test : Test g hh F

end
variable {C p : ℝ}
namespace World
variable (T : World C)

abbrev L := Core.side T.k
abbrev Point := Site T.L
abbrev Law := Play T.L
abbrev mesh := T.g.p
def mean := roots T.g T.hh
theorem shape : Frame T.g T.hh C := T.sample.frame
theorem control : Link.Scale T.s := T.shape.scale
theorem positive : 0 < T.s := T.control.base.pt
theorem large : 1 ≤ T.s := T.control.base.big

theorem law (F : Location T.L → ℝ) :
    T.mean F = T.g.lot T.hh (fun a => ∑ x, F (a,x)) / Gas.vol T.L := roots_eq ..

theorem site (F : Location T.L → ℝ) :
    T.mean F = pick T.L (fun x => T.g.lot T.hh (fun a => F (a,x))) := roots_site ..

theorem uniform {F : Location T.L → ℝ}
    (hf : ∀ x, T.g.lot T.hh (fun a => F (a,x)) ≤ p) : T.mean F ≤ p := by
  rw [T.site];exact Avg.le _ hf

theorem compare {F G : Location T.L → ℝ}
    (he : ∀ a, ∑ i, F (a,i) ≤ ∑ i, G (a,i)) : T.mean F ≤ T.mean G := by
  rw [T.law,T.law];exact div_le_div_of_nonneg_right (Avg.mono _ he) (Gas.vol_pos _).le

theorem shift (F : Location T.L → ℝ) (v : T.Point) :
    T.mean (fun u => F (u.1,u.2+v)) = T.mean F :=
  roots_perm _ _ F (fun _ => Equiv.addRight v)

end World

abbrev Spot (T : World C) := Location T.L
abbrev Local (C : ℝ) := (T : World C) → Spot T → ℝ
abbrev Event (C : ℝ) := (T : World C) → Spot T → Prop

end Dyson.Pool
