module
public import Dyson.Flat.Shade

@[expose] public section
noncomputable section
namespace Dyson.Flat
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

theorem P_eval (μ : Mesh L) (n : ℕ) (x y : Site L) :
    P μ n x y = μ.run n (fun r => Ledger.one (dest r x = y)) := rfl

theorem P_pos (μ : Mesh L) (n : ℕ) (x y : Site L) : 0 ≤ P μ n x y :=
  (μ.run n).ge (fun _ => Ledger.one_nn _)

theorem P_one (μ : Mesh L) (n : ℕ) (x : Site L) : ∑ y, P μ n x y = 1 := by
  simpa using act μ n x (fun _ => 1)

theorem P_sub (μ : Mesh L) (n : ℕ) : Submarkov (P μ n) :=
  ⟨P_pos _ _,fun x => (P_one _ _ x).le⟩

theorem symmetry (μ : Mesh L) (n : ℕ) (x y : Site L) : P μ n x y = P μ n y x := by
  rw [P_eval,P_eval,← Mesh.reverse]
  refine same _ _ fun r _ => ?_
  have he : dest r.reverse x = y ↔ dest r y = x := by
    constructor
    · rintro rfl;simpa using dest_reverse r.reverse x
    · rintro rfl; exact dest_reverse r y
  simp only [he]

theorem P_zero (μ : Mesh L) : P μ 0 = 1 := by
  ext i j
  rw [P_eval,Mesh.run_zero,one_zero,Matrix.one_apply];rfl

theorem P_mul (μ : Mesh L) (m n : ℕ) : P μ m * P μ n = P μ (m+n) := by
  ext i j
  rw [Matrix.mul_apply,act]
  exact (stroll_add μ m n i (fun t => Ledger.one (t=j))).symm

theorem P_lip (μ : Mesh L) (n : ℕ) (x : Site L) (hv : v ∈ dirs) :
    ∑ y, |P μ n (x+reduce L v) y-P μ n x y| ≤ shade μ n := by
  let f y := if 0 ≤ P μ n (x+reduce L v) y-P μ n x y then (1:ℝ) else -1
  have hf (y : Site L) : |f y| ≤ 1 := by unfold f;split <;> simp
  apply le_trans _ ((le_abs_self _).trans (lip μ n x hv hf))
  rw [← act,← act,← sum_sub_distrib]
  apply le_of_eq;apply sum_congr rfl;intro y _
  rw [← sub_mul,abs_eq_max_neg]
  unfold f;split <;> simp <;> linarith

end Dyson.Flat
