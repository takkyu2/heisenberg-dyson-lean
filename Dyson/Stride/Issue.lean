module
public import Dyson.Stride.Permit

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

def errorPrice := 2*(Bloch.price1+1)+1
theorem error_pos : 0 < errorPrice := by have := Bloch.price1_pos;unfold errorPrice;positivity

theorem free_max (hs : 1 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Thermal.returnSum s z ≤ Bloch.coldSum/s^(3/2:ℝ) := by
  apply le_trans _ (Bloch.returns_le hs)
  refine (Bloch.free_summable hs hz).tsum_le_tsum (fun j => ?_)
    (Bloch.free_summable hs ⟨zero_le_one,le_rfl⟩)
  rw [one_pow,one_mul]
  exact mul_le_of_le_one_left (Thermal.heat_origin_nonneg _) (pow_le_one₀ hz.1 hz.2)

theorem rate_cost : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s, ∀ hh : 0 ≤ h,
      |load g.p (g.n+g.n) hh-2*Thermal.returnSum s (exp (-h))| ≤ errorPrice/s^(66/25:ℝ) := by
  filter_upwards [Bloch.D1_fixed,eventually_ge_atTop (1:ℝ)] with s hd hs h hh
  let ε := 1/s^(66/25:ℝ)
  have he : 0 < ε := by unfold ε;positivity
  filter_upwards [hd h hh ε he] with k hk
  have hu := (Metric.tendsto_nhds.mp (load_limit (side k) (by linarith : 0 ≤ s) hh.le) ε he)
  filter_upwards [hu] with g hg h'
  rw [Real.dist_eq] at hg
  rw [Bloch.depression] at hk
  rw [errorPrice,add_div,mul_div_assoc,add_div]
  unfold ε at *
  rw [abs_le];constructor <;> linarith only [(abs_lt.mp hg).1,(abs_lt.mp hg).2,
    (abs_le.mp hk).1,(abs_le.mp hk).2]

theorem enough.load (H : enough s) (hh : 0 ≤ h)
    (he : |ε - 2*Thermal.returnSum s (exp (-h))| ≤ errorPrice/s^(66/25:ℝ)) :
    ε ≤ ceiling s := by
  have hs : 1 ≤ s := by linarith [H.1]
  have hb := free_max hs (Labels.range hh)
  have ht := Bloch.slower error_pos.le hs (by norm_num : (3:ℝ)/2 ≤ 66/25)
  have hu : ε ≤ (2*Bloch.coldSum + errorPrice)/s^(3/2:ℝ) := by
    rw [add_div,mul_div_assoc];linarith only [hb,ht,(abs_le.mp he).2]
  apply hu.trans;apply div_le_div_of_nonneg_right _ (by positivity)
  unfold sizeConst errorPrice
  linarith [Bloch.coldSum_pos,Bloch.coldHeat_pos,Bloch.price1_pos]

end Dyson.Stride
