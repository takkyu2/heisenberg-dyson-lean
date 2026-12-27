module
public import Dyson.Flat.Upper
public import Dyson.Flat.Symmetric

@[expose] public section
noncomputable section
namespace Dyson.Flood
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Rotation
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono dampStep)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open Dyson.Thermal (heat spectral)
open Dyson.Flat (P P_pos P_one P_mul P_sub P_zero shade shade_total shade_nn P_lip)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}

def gate (μ : Mesh L) (B : SetL L) (c : Tick L) : M (Site L) :=
  of fun i j => μ.atom (fun a => Ledger.one (Gas.swap (repl B c a) i = j))

def course (μ : Mesh L) (B : SetL L) (r : Story L) : M (Site L) :=
  of fun i j => μ.run r.length (fun w => Ledger.one (dest (update B r w) i = j))

theorem gate_eval (μ : Mesh L) (B : SetL L) (c : Tick L) (i : Site L)
    (f : Site L → ℝ) :
    ∑ j, gate μ B c i j * f j = μ.atom (fun a => f (Gas.swap (repl B c a) i)) := by
  simp only [gate,Matrix.of_apply,← Avg.mul,← Avg.sum]
  simp [Flat.one_zero]

theorem gate_pos (μ : Mesh L) (B : SetL L) (c : Tick L) (i j : Site L) :
    0 ≤ gate μ B c i j := by
  rw [gate,Matrix.of_apply];exact μ.atom.ge (fun _ => Ledger.one_nn _)

theorem gate_sum (μ : Mesh L) (B : SetL L) (c : Tick L) (i : Site L) :
    ∑ j, gate μ B c i j = 1 := by simpa using gate_eval μ B c i (fun _ => 1)

theorem gate_symm (μ : Mesh L) (B : SetL L) (c : Tick L) (i j : Site L) :
    gate μ B c i j = gate μ B c j i := by
  have he (c : Tick L) : Gas.swap c i = j ↔ Gas.swap c j = i := by
    constructor <;> rintro rfl <;> apply swap_swap
  simp only [gate,Matrix.of_apply]; congr 1; funext a; exact congrArg Ledger.one (propext (he _))

@[simp] theorem empty (μ : Mesh L) (B : SetL L) :
    course μ B [] = 1 := by
  ext i j
  simp [course,Screen.update,Flat.one_zero,dest,Matrix.one_apply]

theorem front (μ : Mesh L) (B : SetL L) (c : Tick L) (r : Story L) :
    course μ B (c::r) = gate μ B c * course μ (send B c) r := by
  ext i j
  rw [Matrix.mul_apply,gate_eval μ B c i (fun k => course μ (send B c) r k j)]
  simp only [course,Matrix.of_apply,List.length_cons,Mesh.front,Screen.update,dest,Equiv.Perm.mul_apply]

theorem join (μ : Mesh L) (B : SetL L) (r w : Story L) :
    course μ B (r++w) = course μ B r * course μ (travel B r) w := by
  induction r generalizing B with
  | nil => simp
  | cons c r ih => rw [List.cons_append,front,front,ih,travel_front,Matrix.mul_assoc]

theorem course_sub (μ : Mesh L) (B : SetL L) (r : Story L) : Submarkov (course μ B r) := by
  induction r generalizing B with
  | nil => rw [empty];exact Submarkov.one
  | cons c r ih =>
    rw [front];exact (Submarkov.mk (gate_pos μ B c) (fun _ => (gate_sum ..).le)).mul (ih _)

end Dyson.Flood
