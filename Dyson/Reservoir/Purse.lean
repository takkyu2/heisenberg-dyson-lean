module
public import Dyson.Reservoir.Credit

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

theorem plain_cost (μ : Mesh L) (b : Site L → ℝ) :
    μ.atom (purse b) = 6*μ.d*money b := by
  rw [Mesh.expand]
  simp only [purse,sub_zero,zero_add]
  rw [count_edges (fun i => exp (b i)),money];ring

theorem comparable (hh : 0 ≤ h) (r w : Story L) (a : Edge L) :
    Screen.density h (r ++ some a :: w) ≤ 4*Screen.density h (r ++ none :: w) := by
  simp only [Screen.density,dest_join,dest,Gas.swap,mul_one,mul_assoc]
  rw [Ledger.swap_right,← mul_assoc]
  exact Ledger.phase_swap hh _ _ _

theorem cost (hμ : Slow μ) (hh : 0 ≤ h) (r w : Story L) (b : Site L → ℝ) :
    μ.atom (fun c => Screen.density h (r++c::w)*purse b c) ≤
      48*μ.d*(μ.atom (fun c => Screen.density h (r++c::w)*money b)) := by
  have he (c : Tick L) :
      Screen.density h (r++c::w)*purse b c ≤
        4*Screen.density h (r++none::w)*purse b c := by
    cases c with
    | none => simp [purse]
    | some a => exact mul_le_mul_of_nonneg_right (comparable hh r w a) (purse_nn ..)
  apply (μ.atom.mono he).trans
  rw [Avg.scale,plain_cost,Avg.mul]
  have h₁ := (Layer.phase_pos (dest (r++none::w)) h).le
  change 0 ≤ Screen.density h (r++none::w) at h₁
  have hs : Screen.density h (r++none::w) ≤ 2 * μ.atom (fun c =>
      Screen.density h (r++c::w)) := by
    change _ ≤ 2 * μ.pull (fun c => Screen.density h (r++c::w))
    rw [Mesh.pull]
    have hn : 0 ≤ ∑ a : Edge L, Screen.density h (r++some a::w) :=
      sum_nonneg fun _ _ => (Layer.phase_pos ..).le
    unfold Slow at hμ
    nlinarith only [h₁,hμ,mul_nonneg μ.nn hn]
  have hu : 0 ≤ money b := sum_nonneg fun _ _ => (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg μ.nn hu)]

theorem next (μ : Mesh L) (hb : Range K b₂) (c : Tick L) :
    (1+10000*μ.d)*money (credit μ K b₂ c) ≤
      money b₂ + 10000*μ.d*vol L + 18*purse b₂ c := by
  have he := sum_le_sum (s:=univ) fun i _ => credit_exp μ hb c i
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at he
  simp only [money,vol]
  linarith only [he,mul_le_mul_of_nonneg_left (total_strike c) (purse_nn b₂ c)]

end Dyson.Reservoir
