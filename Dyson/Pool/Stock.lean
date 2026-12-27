module
public import Dyson.Pool.Poly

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

structure Stock (F : Local C) : Prop where
  nn : ∀ T u, 0 ≤ F T u
  moment : ∀ n : ℕ, Poly fun T => T.mean fun u => F T u^n

theorem Stock.mean (h : Stock F) : Poly (fun T => T.mean (F T)) := by
  simpa only [pow_one] using h.moment 1

theorem Stock.uniform (hx : Poly X) (hn : ∀ T, 0 ≤ X T) :
    Stock (fun T _ => X T) where
  nn T _ := hn T
  moment n := by simpa only [Avg.const] using hx.pow n

theorem Stock.const (hp : 0 ≤ p) : Stock (fun (_ : World C) _ => p) :=
  uniform (Poly.const _) (fun _ => hp)

theorem Stock.time : Stock (fun (T : World C) _ => T.s) :=
  uniform Poly.time fun T => T.positive.le

theorem Stock.dom (h : Stock F) (hn : ∀ T u, 0 ≤ G T u) (he : ∀ T u, G T u ≤ F T u) :
    Stock G where
  nn := hn
  moment n := (h.moment n).computed (fun T => Avg.ge _ fun u => pow_nonneg (hn T u) n)
    fun T => Avg.mono _ fun u => pow_le_pow_left₀ (hn T u) (he T u) _

theorem Stock.congr (h : Stock F) (he : ∀ T u, F T u = G T u) :
    Stock G := (show F = G from funext fun T => funext (he T)) ▸ h

theorem pow_plus (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    (p+q)^n ≤ 2^n*(p^n+q^n) := by
  rcases le_total p q with h|h
  · apply le_trans (pow_le_pow_left₀ (by positivity) (show p+q ≤ 2*q by linarith) n)
    rw [mul_pow];gcongr;exact le_add_of_nonneg_left (by positivity)
  apply le_trans (pow_le_pow_left₀ (by positivity) (show p+q ≤ 2*p by linarith) n)
  rw [mul_pow];gcongr;exact le_add_of_nonneg_right (by positivity)

theorem Stock.add (h : Stock F) (k : Stock G) : Stock (fun T u => F T u+G T u) where
  nn T u := add_nonneg (h.nn T u) (k.nn T u)
  moment n := by
    apply (((h.moment n).add (k.moment n)).scale (2^n)).computed
    · exact fun T => Avg.ge _ fun u => pow_nonneg (add_nonneg (h.nn T u) (k.nn T u)) _
    intro T;rw [← Avg.add,← Avg.scale]
    exact Avg.mono _ fun u => pow_plus (h.nn T u) (k.nn T u) n

theorem Stock.mul (h : Stock F) (k : Stock G) : Stock (fun T u => F T u*G T u) where
  nn T u := mul_nonneg (h.nn T u) (k.nn T u)
  moment n := by
    apply ((h.moment (n*2)).root.mul (k.moment (n*2)).root).computed
    · exact fun T => Avg.ge _ fun u => pow_nonneg (mul_nonneg (h.nn T u) (k.nn T u)) _
    intro T;simp only [mul_pow,pow_mul]
    exact schwarz _ _ _ le_rfl le_rfl

theorem Stock.scale (h : Stock F) (hp : 0 ≤ p) : Stock (fun T u => p*F T u) :=
  (Stock.const hp).mul h

theorem Stock.pow (h : Stock F) (n : ℕ) : Stock (fun T u => F T u^n) where
  nn T u := pow_nonneg (h.nn T u) _
  moment j := by simpa only [pow_mul] using h.moment (n*j)

theorem Stock.shift (h : Stock F) (v : ∀ T : World C, T.Point) :
    Stock (fun T u => F T (u.1,u.2+v T)) where
  nn T _ := h.nn T _
  moment n := (h.moment n).congr fun T =>
    (T.shift (fun u => F T u^n) (v T)).symm

end Dyson.Pool
