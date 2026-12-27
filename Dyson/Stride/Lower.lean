module
public import Dyson.Stride.Combine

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

def capConst := 1 + (2:ℝ)^(3/2:ℝ)*Bloch.coldSum
def shortPrice := capConst*sizeConst + 2*scale*sizeConst*rich + 1

theorem cap_pos : 0 < capConst := by
  have := Bloch.coldSum_pos;unfold capConst;positivity

theorem short_pos : 0 < shortPrice := by
  have := cap_pos
  have h₁ := scale_pos
  have h₂ := size_pos
  have h₃ := rich_pos
  unfold shortPrice;positivity

theorem square (hs : 1 ≤ s) :
    Influx.capacity s * ceiling s ≤ capConst*sizeConst/s^(9/4:ℝ) := by
  change capConst / s^(3/2:ℝ) * (sizeConst / s^(3/2:ℝ)) ≤ _
  rw [div_mul_div_comm,← Real.rpow_add (zero_lt_one.trans_le hs)]
  exact Bloch.slower (mul_nonneg cap_pos.le size_pos.le) hs (by norm_num)

theorem D12_lower : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s, shortfall g hh.le
      (Influx.reference s (exp (-h)) (Influx.periods s)) ≤ shortPrice / s^(9/4:ℝ) := by
  filter_upwards [issued,eventually_ge_atTop (4:ℝ)] with s H hs h hh
  filter_upwards [H h hh] with k hk
  have hp : 1 ≤ s := by linarith
  have ht := (euler_vanish (side k) s (Influx.periods s)).eventually_le_const
    (show 0 < 1/s^(9/4:ℝ) by positivity)
  filter_upwards [hk,ht] with g hg hu
  apply (total_loss g hh (by linarith) _).trans
  rw [sum_add_distrib,shortPrice,add_div,add_div]
  rw [add_assoc (capConst*sizeConst / _)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hg.fee (Influx.capacity_pos g.time).le).trans
    (square hp)) (add_le_add ((sum_le_sum (fun _ hj =>
      miss_estimate hg (mem_range.mp hj))).trans (series hp)) hu)

end Dyson.Stride
