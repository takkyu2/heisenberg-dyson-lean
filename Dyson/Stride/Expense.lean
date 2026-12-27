module
public import Dyson.Stride.Lower

@[expose] public section
noncomputable section
namespace Dyson.Stride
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
open Dyson.Reservoir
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
variable {cost₁ cost₂ : ℕ → ℝ} {width width' : ℝ} {τ : Equiv.Perm (Site L)}

def knob (s : ℝ) := 1/s^(3/4:ℝ)

theorem tune (hs : 4 ≤ s) : knob s ∈ Set.Ioc (0:ℝ) (1/2) := by
  refine ⟨by unfold knob;positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  have he : 2 ≤ √s := by exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rw [Real.sqrt_eq_rpow] at he
  exact he.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

def budget := 4*capConst*(5+2*sizeConst)
theorem budget_pos : 0 < budget := by
  have := cap_pos;have hs := size_pos;unfold budget;positivity

theorem allowance (g : Grid L s) (hl : load g.p (g.n+g.n) hh ≤ ceiling s)
    (he : (↑(g.n+g.n):ℝ)*(Information.err L*g.p.d^2) ≤ 1/s^(3/2:ℝ)) :
    4*Influx.capacity s*expense g hh (knob s) ≤ budget/s^(9/4:ℝ) := by
  have hp := g.time
  have hb : knob s ^ 2 = 1/s^(3/2:ℝ) := by
    rw [knob,div_pow,one_pow,← Real.rpow_mul_natCast hp.le];norm_num
  have hk : 0 < knob s := by unfold knob;positivity
  rw [expense,hb]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))) he)
    hk.le) (mul_nonneg (by norm_num : (0:ℝ)≤4) (Influx.capacity_pos hp).le))
  have hu : s^(9/4:ℝ)*s^(3/4:ℝ) = s^(3/2:ℝ)*s^(3/2:ℝ) := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp];norm_num
  unfold ceiling budget knob
  change 4*(capConst/s^(3/2:ℝ))*_ ≤ _
  apply le_of_eq
  field_simp
  linear_combination (capConst*(5+2*sizeConst))*hu

end Dyson.Stride
