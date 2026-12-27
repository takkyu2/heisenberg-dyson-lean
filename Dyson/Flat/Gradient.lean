module
public import Dyson.Flat.Row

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

theorem variance (μ : Mesh L) (x : Site L) (hv : v ∈ dirs) (f : Site L → ℝ) :
    μ.d/2*(f (x + reduce L v)-f x)^2 ≤
      walk μ 1 x (fun y => f y^2) - walk μ 1 x f ^ 2 := by
  let M := walk μ 1 x f
  have he : walk μ 1 x (fun y => (f y-M)^2) =
      walk μ 1 x (fun y => f y^2) - M^2 := by
    simp only [sub_sq,Avg.add,Avg.sub,Avg.mul,Avg.scale,Avg.const]
    unfold M;ring
  change _ ≤ _ - M^2
  rw [← he,move]
  have hl := single_le_sum (f:=fun w => (f (x+reduce L w)-M)^2) (fun _ _ => sq_nonneg _) hv
  have hm : μ.d ≤ 1-6*μ.d := by linarith [μ.hs]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hl μ.nn))
  linarith only [mul_nonneg μ.nn (sq_nonneg (f (x+reduce L v)+f x-2*M))]

theorem smooth (μ : Mesh L) (n : ℕ) (x : Site L) (hv : v ∈ dirs) (f : Site L → ℝ) :
    (n+1:ℝ)*μ.d/2*(walk μ n (x+reduce L v) f - walk μ n x f)^2 ≤
      walk μ (n+1) x (fun y => f y^2) - walk μ (n+1) x f ^ 2 := by
  induction n generalizing f with
  | zero => simpa using variance μ x hv f
  | succ n ih =>
    have ha := ih (fun y => walk μ 1 y f)
    have hb := (walk μ (n+1) x).mono (fun y => variance μ y hv f)
    simp only [Avg.sub,Avg.scale] at hb
    have hc := (walk μ (n+1) x).square (fun i => f (i+reduce L v) - f i)
    rw [Avg.sub,← translate] at hc
    rw [← stroll_add,← stroll_add μ n 1 x,← stroll_add μ (n+1) 1 x] at ha
    rw [← stroll_add] at hb
    rw [Nat.cast_succ]
    linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (by linarith [μ.nn] : 0 ≤ μ.d/2)]

end Dyson.Flat
