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

theorem oscillate (μ : Mesh L) (n : ℕ) (x : Site L) (p : Cubic.Site) (k : Wave) :
    μ.run n (fun r => mode (p+disp r x) k) = dampStep μ.d k ^ n * mode p k := by
  induction n with
  | zero => simp [disp]
  | succ n ih =>
    rw [Mesh.back]
    simp only [disp_join,disp,add_zero,← add_assoc,Mesh.cosine,Avg.scale,ih,pow_succ',mul_assoc]

def liftP (μ : Mesh L) (n : ℕ) (x : Site L) (p : Cubic.Site) :=
  μ.run n (fun r => Cubic.delta (p+disp r x))

theorem lift_eq (μ : Mesh L) (n : ℕ) (x : Site L) (p : Cubic.Site) :
    liftP μ n x p = Cubic.fourier (fun k => dampStep μ.d k ^ n) p := by
  have hf (v : Cubic.Site) : Integrates 0 0 (mode v) (Cubic.delta v) := by
    refine ⟨Cubic.cont_mode _,?_⟩
    simpa only [Collision.charge,spectral,zero_div,zero_mul,mul_zero,sub_zero,exp_zero,one_mul,
      Cubic.fourier,mul_one] using Cubic.fourier_one v
  have he := Integrates.run μ n (fun r k => mode (p+disp r x) k)
    (fun r => Cubic.delta (p+disp r x)) (fun _ => hf _)
  rw [liftP,← he.2]
  simp only [oscillate,Collision.charge,spectral,zero_div,zero_mul,mul_zero,sub_zero,exp_zero,one_mul,Cubic.fourier,mul_comm]

theorem lift_bound (μ : Mesh L) (n : ℕ) (x : Site L) (p : Cubic.Site) :
    |liftP μ n x p - heat (n*μ.d) p| ≤ 144*n*μ.d^2 := by
  rw [lift_eq,heat,Cubic.fourier,Cubic.fourier,← mean_sub (by fun_prop) (by fun_prop)]
  apply le_trans _ (mean_const (144*n*μ.d^2)).le
  apply mean_abs (intCube (by fun_prop)) (intCube (by fun_prop))
  refine Eventually.of_forall fun k => ?_
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mode_abs ..)).trans (euler μ.nn μ.hs n k)

theorem P_lower (μ : Mesh L) (n : ℕ) (hp : y + reduce L p = x) :
    heat (n*μ.d) p - 144*n*μ.d^2 ≤ P μ n x y := by
  apply le_trans (b:=liftP μ n x p)
  · linarith [(abs_le.mp (lift_bound μ n x p)).1]
  apply Avg.mono
  intro r
  by_cases hr : p + disp r x = 0
  · have hx : dest r x = y := by
      rw [← landing μ.wide,show disp r x = -p by exact eq_neg_of_add_eq_zero_right hr,
        reduce_neg,← hp];simp
    simp [Cubic.delta,hr,Ledger.one,hx]
  rw [Cubic.delta,ite_eq_right hr]; exact Ledger.one_nn _

end Dyson.Flat
