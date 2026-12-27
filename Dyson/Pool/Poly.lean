module
public import Dyson.Pool.Rate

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

theorem Poly.of_size {G : ℝ → ℝ} (h : Size p G) :
    Poly (fun T : World C => G T.s) := (Rate.of_size h).poly

theorem Poly.const (c : ℝ) : Poly (fun _ : World C => c) := (Rate.const _).poly

theorem Poly.time : Poly (World.s (C:=C)) := Rate.time.poly

theorem Poly.abs (h : Poly X) : Poly (fun T => |X T|) := by
  obtain ⟨_,h⟩ := h;exact h.abs.poly

theorem Poly.mul (h : Poly X) (k : Poly Y) : Poly (fun T => X T*Y T) := by
  obtain ⟨_,h⟩ := h;obtain ⟨_,k⟩ := k;exact (h.mul k).poly

theorem Poly.scale (h : Poly X) (c : ℝ) : Poly (fun T => c*X T) := (Poly.const _).mul h

theorem Poly.add (h : Poly X) (k : Poly Y) : Poly (fun T => X T+Y T) := by
  obtain ⟨_,h⟩ := h;obtain ⟨_,k⟩ := k;exact (h.add k).poly

theorem Poly.pow (h : Poly X) (n : ℕ) : Poly (fun T => X T^n) := by
  obtain ⟨_,h⟩ := h;exact (h.pow n).poly

theorem Poly.root (h : Poly X) : Poly (fun T => √(X T)) := by
  obtain ⟨_,h⟩ := h;exact h.root.poly

theorem Poly.le (h : Poly X) (he : ∀ T, |Y T| ≤ X T) : Poly Y := by
  obtain ⟨_,h⟩ := h;exact (h.le he).poly

theorem Poly.computed (h : Poly X) (hn : ∀ T, 0 ≤ Y T) (he : ∀ T, Y T ≤ X T) :
    Poly Y := by obtain ⟨_,h⟩ := h;exact (h.computed hn he).poly

theorem Poly.congr (h : Poly X) (he : ∀ T, X T = Y T) : Poly Y := funext he ▸ h

theorem Swift.of_fast {G : ℝ → ℝ} (h : Fast G) :
    Swift (fun T : World C => G T.s) := fun p => Rate.of_size (h p)

theorem Swift.poly (h : Swift X) : Poly X := (h 0).poly

theorem Swift.abs (h : Swift X) : Swift (fun T => |X T|) := fun p => (h p).abs

theorem Swift.add (h : Swift X) (k : Swift Y) : Swift (fun T => X T+Y T) :=
  fun p => (h p).sum (k p)

theorem Swift.root (h : Swift X) : Swift (fun T => √(X T)) :=
  fun p => (h (p*2)).root.weaken (by linarith)

theorem Swift.mul (h : Swift X) (k : Poly Y) : Swift (fun T => X T*Y T) := by
  obtain ⟨p,k⟩ := k;exact fun q => ((h (q-p)).mul k).weaken (by linarith)

theorem Poly.fast (h : Poly X) (k : Swift Y) : Swift (fun T => X T*Y T) := by
  obtain ⟨p,h⟩ := h;exact fun q => (h.mul (k (q-p))).weaken (by linarith)

theorem Swift.scale (h : Swift X) (c : ℝ) : Swift (fun T => c*X T) :=
  fun p => (h p).scale c

theorem Swift.le (h : Swift X) (he : ∀ T, |Y T| ≤ X T) : Swift Y :=
  fun p => (h p).le he

theorem Swift.computed (h : Swift X) (hn : ∀ T, 0 ≤ Y T) (he : ∀ T, Y T ≤ X T) :
    Swift Y := fun p => (h p).computed hn he

theorem Swift.congr (h : Swift X) (he : ∀ T, X T = Y T) : Swift Y := funext he ▸ h

theorem Swift.far : Swift (fun T : World C => (T.L:ℝ)⁻¹) :=
  (Swift.of_fast Growth.dust_fast).computed (fun _ => by positivity) fun T => T.far

end Dyson.Pool
