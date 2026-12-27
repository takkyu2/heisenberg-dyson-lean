module
public import Dyson.Flood.Column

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

theorem neighbor (μ : Mesh L) (n : ℕ) (a : Edge L) (i : Site L) :
    ∑ j, |P μ n (Gas.swap (some a) i) j - P μ n i j| ≤ shade μ n * ends a i := by
  rcases inc_cases μ.wide a i with he|he
  · rw [(inc_zero μ.wide ..).mp he]
    simp only [sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (shade_nn ..) (ends_nn ..)
  have ht := P_lip μ n i he
  rw [to_dest μ.wide] at ht
  apply ht.trans (le_mul_of_one_le_right (shade_nn ..) (ends_iff _ _ ?_))
  by_contra h
  have h₀ : inc (some a) i = 0 := (inc_zero μ.wide ..).mpr
    (Equiv.swap_apply_of_ne_of_ne (Ne.symm (not_or.mp h).1) (Ne.symm (not_or.mp h).2))
  have h₁ := rad_one he;rw [h₀,rad_zero] at h₁;norm_num at h₁

theorem row_transition (μ : Mesh L) (B D : SetL L) (c : Tick L) (n : ℕ) (i : Site L) :
    ∑ j, |(gate μ B c * P μ n) i j - (gate μ D c * P μ n) i j| ≤
      ∑ a, |rate μ B c a - rate μ D c a| * (shade μ n * ends a i) := by
  have he (j : Site L) :
      |(gate μ B c * P μ n) i j - (gate μ D c * P μ n) i j| ≤
      ∑ a, |rate μ B c a - rate μ D c a| *
        |P μ n (Gas.swap (some a) i) j - P μ n i j| := by
    simp only [Matrix.mul_apply,rate_act μ _ _ i (fun k => P μ n k j),
      add_sub_add_left_eq_sub,← sum_sub_distrib,← sub_mul]
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun a => (rate μ B c a-rate μ D c a)*
      (P μ n (Gas.swap (some a) i) j-P μ n i j)) univ
  apply le_trans (sum_le_sum fun j _ => he j)
  rw [sum_comm]
  apply sum_le_sum;intro a _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (neighbor ..) (abs_nonneg _)

end Dyson.Flood
