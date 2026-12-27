module
public import Dyson.Reservoir.Clip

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

theorem progress (μ : Mesh L) (B : SetL L) (c : Tick L) (τ : Equiv.Perm (Site L))
    (hx : cap X C) (hc : crowded X H C b₂) (hb : Range K b₂) (i : Site L) :
    traffic (sail X (pulse μ (tag B τ) c)) i ≤
      H + C*(rateCap K*μ.d) + C*credit μ K b₂ c i + C*leak K b₂ c i := by
  have hv : traffic (sail X (pulse μ (tag B τ) c)) i - traffic (X*gate μ B c) i ≤
      C*(24*μ.d+2*strike c i) := by
    rw [traffic,traffic,← sum_sub_distrib]
    exact (le_abs_self _).trans ((abs_sum_le_sum_abs ..).trans (variation μ B c i τ hx))
  have hp := (hx 0 0).1.trans (hx 0 0).2
  linarith only [hv,incoming μ B c i hc,mul_le_mul_of_nonneg_left (shift μ hb B c i) hp]

theorem advance (μ : Mesh L) (B : SetL L) (c : Tick L) (τ : Equiv.Perm (Site L))
    (hx : cap X C) (hc : crowded X H C b₂) (hb : Range K b₂) (hH : 0 ≤ H) :
    ∃ Y, cap Y C ∧ crowded Y (H+C*(rateCap K*μ.d)) C (credit μ K b₂ c) ∧
      Flood.loss (sail X (pulse μ (tag B τ) c)) Y ≤ C*tollAt K b₂ c := by
  let f i := H+C*(rateCap K*μ.d)+C*credit μ K b₂ c i
  have hp := (hx 0 0).1.trans (hx 0 0).2
  have hk := (hb 0).1.trans (hb 0).2
  have hd := μ.hd
  have hf (i : Site L) : 0 ≤ f i := by
    have hv := (credit_range μ hk b₂ c i).1
    unfold f rateCap;positivity
  have ht := cap_gate μ c (tag B τ) hx
  obtain ⟨hu,hv⟩ := clamp ht hf
  refine ⟨_,hu,hv,(clamp_loss ht hf (fun i => mul_nonneg hp (leak_nn K b₂ c i))
    (progress μ B c τ hx hc hb)).trans ?_⟩
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (toll_le ..) hp

end Dyson.Reservoir
