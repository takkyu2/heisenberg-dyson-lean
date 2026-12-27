module
public import Dyson.Stride.Rent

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

def permit (s : ℝ) := 1/(2*s^5)^(3/2:ℝ)
theorem permit_pos (hs : 0 < s) : 0 < permit s := by unfold permit;positivity

theorem enough.flat (H : enough s) (g : Grid L s)
    (hl : 12*(2*s^5)/L ≤ permit s/2) (hd : 144*(2*s^5)*g.p.d ≤ permit s/2)
    (hn : n ≤ Influx.periods s*g.n) (ht : s/4 ≤ elapsed g n) :
    cap (P g.p n) (peak (elapsed g n)) := by
  intro x y
  refine ⟨P_pos ..,(Flat.P_upper g.p n x y).trans ?_⟩
  have hb := H.time g hn
  have he : 1 ≤ elapsed g n := by linarith [H.1]
  have hp : 0 < elapsed g n := by linarith
  have hm : 144*n*g.p.d^2 ≤ permit s/2 := by
    rw [show 144*n*g.p.d^2 = 144*elapsed g n*g.p.d by unfold elapsed;ring]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤144)) g.p.nn) hd
  have hu : 12*elapsed g n/L ≤ permit s/2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
      (by positivity : 0 ≤ (L:ℝ))).trans hl
  have hv : permit s ≤ 1/(elapsed g n)^(3/2:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.rpow_le_rpow hp.le hb (by norm_num))
  change heat (elapsed g n) 0 + _ + 12*elapsed g n/L ≤ _
  rw [peak,← three hp,add_div]
  linarith only [hv,hm,hu,Bloch.heat_le he]

theorem enough.large (H : enough s) :
    ∀ᶠ j in atTop, 12*(2*s^5)/(side j:ℝ) ≤ permit s/2 := by
  have hp := permit_pos (by linarith [H.1] : 0 < s)
  exact ((tendsto_const_nhds (x:=12*(2*s^5))).div_atTop side_limit).eventually_le_const
    (by positivity)

theorem enough.mesh (H : enough s) (L : ℕ) [NeZero L] :
    ∀ᶠ g in fine L s, 144*(2*s^5)*g.p.d ≤ permit s/2 := by
  have hp := permit_pos (by linarith [H.1] : 0 < s)
  exact ((Grid.vanishes L s).const_mul (144*(2*s^5))).eventually_le_const (by
    rw [mul_zero];positivity)

end Dyson.Stride
