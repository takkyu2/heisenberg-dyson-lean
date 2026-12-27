module
public import Dyson.Pool.Stock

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

def Rare (P : Event C) : Prop := Swift fun T => T.mean fun u => one (P T u)

def Small (F : Local C) : Prop := Swift fun T => T.mean fun u => |F T u|

theorem Rare.sub (h : Rare P) (he : ∀ T u, Q T u → P T u) : Rare Q :=
  Swift.computed h (fun _ => Avg.ge _ fun _ => one_nn _)
    fun T => Avg.mono _ fun u => one_mono (he T u)

theorem Rare.union (h : Rare P) (k : Rare Q) :
    Rare (fun T u => P T u ∨ Q T u) := by
  unfold Rare at *
  apply (h.add k).computed (fun _ => Avg.ge _ fun _ => one_nn _)
  intro T;rw [← Avg.add];exact Avg.mono _ fun _ => split_event id

theorem Rare.shift (h : Rare P) (v : ∀ T : World C, T.Point) :
    Rare (fun T u => P T (u.1,u.2+v T)) :=
  Swift.congr h fun T => (T.shift (fun u => one (P T u)) _).symm

theorem Small.value (h : Small F) : Swift (fun T => T.mean (F T)) :=
  Swift.le h fun T => T.mean.abs_le (F T)

theorem Small.add (h : Small F) (k : Small G) : Small (fun T u => F T u+G T u) := by
  unfold Small at *
  apply (h.add k).computed (fun _ => Avg.ge _ fun _ => abs_nonneg _)
  intro T;rw [← Avg.add];exact Avg.mono _ fun _ => abs_add_le ..

theorem Small.dom (h : Small F) (he : ∀ T u, |G T u| ≤ F T u) : Small G :=
  Swift.computed h (fun _ => Avg.ge _ fun _ => abs_nonneg _)
    fun T => Avg.mono _ fun u => (he T u).trans (le_abs_self _)

theorem Small.of_second (h : Swift (fun T => T.mean fun u => F T u^2)) : Small F := by
  apply h.root.computed (fun _ => Avg.ge _ fun _ => abs_nonneg _)
  intro T;apply le_sqrt_of_sq_le
  simpa only [sq_abs] using T.mean.square (fun u => |F T u|)

theorem Rare.weight (h : Rare P) (k : Poly (fun T => T.mean fun u => F T u^2)) :
    Small (fun T u => one (P T u) * F T u) := by
  unfold Rare at h
  apply (h.root.mul k.root).computed (fun _ => Avg.ge _ fun _ => abs_nonneg _)
  intro T
  simp only [abs_mul,abs_of_nonneg (one_nn _)]
  apply schwarz
  · apply Avg.mono;intro u;unfold Ledger.one;split <;> norm_num
  simp only [sq_abs];exact le_rfl

theorem Rare.charge (_h : Rare P) (k : Stock F) :
    Stock (fun T u => one (P T u)*F T u) :=
  k.dom (fun _ _ => mul_nonneg (one_nn _) (k.nn _ _)) fun _ _ =>
    mul_le_of_le_one_left (k.nn _ _) (one_le _)

theorem Rare.mom (h : Rare P) (k : Stock F) (n : ℕ) (hn : n ≠ 0) :
    Swift (fun T => T.mean fun u => (one (P T u)*F T u)^n) := by
  apply ((h.weight (F:=fun T u => F T u^n) ((k.pow n).moment 2)).value).congr
  intro T;congr 1;funext u
  rw [mul_pow];unfold Ledger.one;split <;> simp [hn]

theorem small_pair (h : Swift (fun T => T.mean fun u => F T u^2))
    (k : Poly (fun T => T.mean fun u => G T u^2)) :
    Small (fun T u => F T u*G T u) := by
  apply (h.root.mul k.root).computed (fun _ => Avg.ge _ fun _ => abs_nonneg _)
  intro T;simp only [abs_mul]
  apply schwarz <;> simp only [sq_abs] <;> exact le_rfl

theorem Rate.pair (h : Rate p (fun T => T.mean fun u => F T u^2))
    (k : Rate q (fun T => T.mean fun u => G T u^2)) :
    Rate (p/2+q/2) (fun T => T.mean fun u => |F T u| * |G T u|) := by
  apply (h.root.mul k.root).computed (fun _ => Avg.ge _ fun _ => by positivity)
  intro T
  apply schwarz <;> simp only [sq_abs] <;> exact le_rfl

end Dyson.Pool
