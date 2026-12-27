module
public import Dyson.Stride.Total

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

def sizeConst := 20*(1 + Bloch.coldHeat + Bloch.coldSum + Bloch.price1)
def ceiling (s : ℝ) := sizeConst/s^(3/2:ℝ)
def threshold (s : ℝ) := s^(1/4:ℝ)

theorem size_pos : 0 < sizeConst := by
  have hh := Bloch.coldHeat_pos
  have hc := Bloch.coldSum_pos
  have hp := Bloch.price1_pos
  unfold sizeConst;positivity

theorem ceiling_pos (hs : 0 < s) : 0 < ceiling s := by
  have := size_pos;unfold ceiling;positivity

theorem threshold_four (hs : 0 ≤ s) : threshold s ^ 4 = s := by
  rw [threshold,← Real.rpow_mul_natCast hs];norm_num

theorem rising : Tendsto threshold atTop atTop := by
  apply tendsto_atTop.2;intro b
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (b^4)] with s hs hb
  by_contra! h
  have hq : 0 ≤ threshold s := by unfold threshold;positivity
  exact (pow_lt_pow_left₀ h hq (by decide : (4:ℕ) ≠ 0)).not_ge (hb.trans_eq (threshold_four hs).symm)

theorem three (hs : 0 < s) : s^(3/2:ℝ) = s*√s := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hs,Real.rpow_one,Real.sqrt_eq_rpow]

theorem room (hs : 0 < s) (hj : 0 < j) :
    peak ((j:ℝ)*(s/2)) ≤ ceiling s := by
  let t := (j:ℝ)*(s/2)
  have ht : 0 < t := by unfold t;positivity
  have hd : s ≤ 2*t := by unfold t;nlinarith [(by exact_mod_cast hj : (1:ℝ) ≤ j)]
  have hu : √s ≤ 2*√t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hs.le,mul_pow,Real.sq_sqrt ht.le];linarith
  have hc := Bloch.coldHeat_pos
  have hv := Bloch.coldSum_pos
  have hp := Bloch.price1_pos
  change peak t ≤ _
  rw [peak,ceiling,three hs,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hd hu (by positivity)
    (by positivity)) (by positivity))
  rw [show 2*t*(2*√t) = 4*(t*√t) by ring,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold sizeConst;linarith

end Dyson.Stride
