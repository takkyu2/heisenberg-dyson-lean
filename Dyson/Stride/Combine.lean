module
public import Dyson.Stride.Issue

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

theorem issued : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s, Law g hh.le (ceiling s) (threshold s) (Influx.periods s) := by
  filter_upwards [eventually_enough,rate_cost] with s H h₀ h hh
  filter_upwards [H.large,h₀ h hh] with k hk hk'
  filter_upwards [H.mesh (side k),hk',Rotation.slow (side k) s] with g hg hq hu
  have ht := g.time
  refine ⟨⟨hu,H.load hh.le (hq hh.le),(ceiling_pos ht).le,by unfold threshold;positivity⟩,
    H.1,fun n hn => ?_,fun _ => H.flat g hk hg,fun j hj => ⟨?_,H.stretch_cost g hj⟩⟩
  · exact (mul_le_mul_of_nonneg_left (H.time g hn) (exp_pos _).le).trans H.2.2
  rw [time_half];exact room ht hj

def eulerTotal (g : Grid L s) (J : ℕ) := ∑ j ∈ range J, eulerFee g j

theorem euler_vanish (L : ℕ) [NeZero L] (s : ℝ) (J : ℕ) :
    Tendsto (fun g : Grid L s => eulerTotal g J) (fine L s) (𝓝 0) := by
  simpa only [mul_zero,sum_const_zero,eulerTotal,eulerFee] using
    tendsto_finsetSum (range J) (fun j _ =>
      (Grid.vanishes L s).const_mul (144*(((j:ℝ)+1)*s)))

theorem series (hs : 1 ≤ s) :
    ∑ j ∈ range (Influx.periods s), scale*ceiling s / (((j:ℝ)+1)*s) ≤
      2*scale*sizeConst*rich/s^(9/4:ℝ) := by
  have hp := zero_lt_one.trans_le hs
  have hv := ceiling_pos hp
  have hm := scale_pos
  have he (j : ℕ) : scale*ceiling s/(((j:ℝ)+1)*s) = scale*ceiling s/s*(1/((j:ℝ)+1)) := by field_simp
  simp_rw [he,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (harmonic hs) (by positivity)).trans_eq
  have hu : s^(9/4:ℝ)*s^(1/4:ℝ) = s^(3/2:ℝ)*s := by
    rw [← Real.rpow_add hp,show (9:ℝ)/4 + 1/4 = 3/2+1 by norm_num,
      Real.rpow_add hp,Real.rpow_one]
  unfold ceiling;field_simp
  linear_combination sizeConst*rich*hu

end Dyson.Stride
