module
public import Dyson.Reservoir.Age

@[expose] public section
noncomputable section
namespace Dyson.Reservoir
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
open Dyson.Flood
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y Z : M (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}
variable {O Q : Site L → M (Site L)} {d₁ : Site L → SetL L} {H : ℝ}
variable {b₂ f₀ f₁ : Site L → ℝ} {u₀ u₁ : ℝ}

theorem e2 : exp 2 ≤ 9 := by
  have he : exp 1 < 3 := exp_one_lt_d9.trans (by norm_num)
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add];nlinarith [exp_pos 1]

theorem credit_step (μ : Mesh L) (hb : Range K b₂) (c : Tick L) (i : Site L) :
    max (b₂ i) (b₂ (Gas.swap c i)) + 2*strike c i ≤
      credit μ K b₂ c i + 10000*μ.d + leak K b₂ c i := by
  rw [credit,min_def]
  have hl := leak_nn K b₂ c i
  have hd := μ.hd
  split
  · have hu := max_le (hb i).2 (hb (Gas.swap c i)).2
    rcases struck μ.wide b₂ c i with h|h
    · rw [h.2];linarith
    by_cases hq : max (b₂ i) (b₂ (Gas.swap c i)) + 2 ≤ K
    · rw [h.1];linarith
    have he : exp K ≤ purse b₂ c * 9 := (exp_le_exp.mpr (le_of_not_ge hq)).trans
      (by rw [exp_add];exact mul_le_mul h.2 e2 (exp_pos _).le (purse_nn ..))
    have hv : 1 ≤ exp (-K) * (purse b₂ c * 9) := by
      rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos K),one_mul]; exact he
    rw [leak,h.1];linarith
  linarith [le_max_right (0:ℝ) (max (b₂ i) (b₂ (Gas.swap c i)) + 2*strike c i - 10000*μ.d)]

theorem credit_exp (μ : Mesh L) (hb : Range K b₂) (c : Tick L) (i : Site L) :
    (1+10000*μ.d) * exp (credit μ K b₂ c i) ≤
      exp (b₂ i) + 10000*μ.d + 9*purse b₂ c*strike c i := by
  have hd := μ.hd
  have hs := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 9 by norm_num) (purse_nn b₂ c))
    (strike_nn c i)
  unfold credit
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (min_le_right _ _)) (by positivity))
  rw [max_def];split
  · apply le_trans (mul_le_mul_of_nonneg_right
      (show 1+10000*μ.d ≤ exp (10000*μ.d) by linarith [add_one_le_exp (10000*μ.d)])
      (exp_pos _).le)
    rw [← exp_add,add_sub_cancel]
    rcases struck μ.wide b₂ c i with h|h
    · rw [h.1,h.2,max_self];simp;positivity
    rw [h.1,mul_one,mul_one,exp_add]
    linarith [mul_le_mul h.2 e2 (exp_pos _).le (purse_nn ..),exp_pos (b₂ i)]
  rw [exp_zero,mul_one];linarith [one_le_exp (hb i).1]

end Dyson.Reservoir
