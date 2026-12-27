module
public import Dyson.Flat.Gradient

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

def shade (μ : Mesh L) (n : ℕ) := 3/√(1+n*μ.d)

theorem shade_nn (μ : Mesh L) (n : ℕ) : 0 ≤ shade μ n := by unfold shade;positivity

theorem lip (μ : Mesh L) (n : ℕ) (x : Site L) (hv : v ∈ dirs) (hf : ∀ x, |f x| ≤ 1) :
    |walk μ n (x+reduce L v) f - walk μ n x f| ≤ shade μ n := by
  have h₁ (i : Site L) : |walk μ n i f| ≤ 1 := ((walk μ n i).abs_le f).trans
    ((walk μ n i).le hf)
  have h₂ := (walk μ (n+1) x).le (fun y => show f y ^2 ≤ 1 by
    nlinarith [(abs_le.mp (hf y)).1,(abs_le.mp (hf y)).2])
  have h₃ := smooth μ n x hv f
  have h₄ := (abs_sub _ _).trans (add_le_add (h₁ (x+reduce L v)) (h₁ x))
  have hd := μ.hd
  rw [shade,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs]
  have h₅ : (walk μ n (x+reduce L v) f - walk μ n x f)^2 ≤ 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h₄ 2).trans (by norm_num)
  linarith only [h₃,h₂,h₅,sq_nonneg (walk μ (n+1) x f),
    mul_nonneg hd.le (sq_nonneg (walk μ n (x+reduce L v) f - walk μ n x f))]

theorem shade_total (μ : Mesh L) (n : ℕ) :
    ∑ j ∈ range n, μ.d*shade μ j ≤ 12*(√(1+n*μ.d)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hd := μ.hd
    let a := 1+(n:ℝ)*μ.d
    have hp : 1 ≤ a := le_add_of_nonneg_right (by positivity)
    have hs : 0 < a := by linarith
    have hq : √(a+μ.d) ≤ 2*√a := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hs.le]
      linarith [μ.dt]
    have ht : μ.d*(3/√a) ≤ 12*(√(a+μ.d)-√a) := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hq
        (sub_nonneg.mpr (Real.sqrt_le_sqrt (show a ≤ a+μ.d by linarith))),
        Real.sq_sqrt (by positivity : 0 ≤ a+μ.d),Real.sq_sqrt hs.le,hd]
    change _ + μ.d*(3/√a) ≤ _
    rw [add_mul,one_mul,← add_assoc]
    unfold a at *;linarith

end Dyson.Flat
