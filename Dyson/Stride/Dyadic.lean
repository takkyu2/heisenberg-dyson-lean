module
public import Dyson.Stride.Error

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

variable {g₀ : Grid L s}

theorem scale_sqrt (hm : m ≤ n) (hb : n ≤ 2*m) (hs : 0 ≤ s) :
    10*√(n*(s/2)) + √(m*(s/2)) ≤ 10*√((↑(n+m):ℝ)*(s/2)) := by
  have hu : (n:ℝ) ≤ 2*m := by exact_mod_cast hb
  have he : √(m*(s/2)) ≤ √(n*(s/2)) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))
  have hh : 11*√(n*(s/2)) ≤ 10*√((↑(n+m):ℝ)*(s/2)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Nat.cast_add]
    nlinarith [mul_le_mul_of_nonneg_right hu hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hs]
  linarith

theorem Law.trail_bound (H : Law g₀ hh ρ K J) (τ : Marks L) (hj : 0 < j) (hb : j ≤ J) :
    error g₀ hh τ (trail g₀ false j) (j*g₀.n) ≤ 200000*vol L*ρ*√(j*(s/2)) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hv := vol_pos L
    have hs := H.big
    have hp := H.pos
    by_cases h : j = 1
    · subst j
      have he := H.initial hb τ le_rfl (by unfold elapsed;rw [g₀.dur];linarith)
      simp only [trail,Bool.false_eq_true,↓reduceIte,mul_one,one_mul,Nat.cast_one]
      rw [elapsed,g₀.dur] at he
      exact he.trans (by gcongr;norm_num)
    let n := (j+1)/2
    let m := j/2
    have hn : 0 < n := by unfold n;omega
    have hm : 0 < m := by unfold m;omega
    have hu : n+m=j := by unfold n m;omega
    have hw : m ≤ n := by unfold n m;omega
    have h₁ := ih n (by omega) hn (by omega)
    have h₂ := H.continue_step hn hm hw (by omega) false τ
    have h₃ := scale_sqrt hw (by unfold n m;omega) (by linarith : 0 ≤ s)
    rw [hu] at h₂ h₃
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (mul_nonneg hv.le hp)]

end Dyson.Stride
