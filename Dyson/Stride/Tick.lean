module
public import Dyson.Stride.Segment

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

def price (μ : Mesh L) (C K : ℝ) (B : SetL L) (b : Site L → ℝ) (c : Tick L) (m : ℕ) :=
  2*shade μ m*(C*addition μ c + 3*Flood.base μ B c) + 2*C*tollAt K b c

theorem ordinary (μ : Mesh L) (C K : ℝ) (B : SetL L) (c : Tick L) :
    Piece μ C 1 (fun _ => gate μ B c) 0 0 0 (price μ 0 K B 0 c) := by
  refine ⟨fun _ => ⟨gate_pos μ _ c,fun i => (gate_sum ..).le⟩,le_rfl,?_⟩
  intro X H hH hw hx hh m
  have ht (i : Site L) : traffic X i ≤ 3 := by
    have hv := hh i;simp only [Pi.zero_apply,mul_zero] at hv;linarith
  rw [sail_const]
  refine ⟨X*gate μ B c,cap_gate μ c (fun _ => B) hx,fun i => ?_,?_⟩
  · simpa using incoming μ B c i hh
  simpa only [same_loss,price,mul_zero,zero_mul,add_zero,zero_add] using
    common_fee μ m c B (fun x i => (hx x i).1) ht (by norm_num)

theorem tagged (μ : Mesh L) (B : SetL L) (τ : Equiv.Perm (Site L)) (c : Tick L)
    (hC : 0 ≤ C) (hCK : C*K ≤ 1) (hb : Range K b₂) :
    Piece μ C 1 (Flood.pulse μ (tag B τ) c) b₂ (credit μ K b₂ c) (C*(rateCap K*μ.d))
      (price μ C K B b₂ c) := by
  have hk := (hb 0).1.trans (hb 0).2
  have hd := μ.hd
  have hp : 0 ≤ C*(rateCap K*μ.d) := by unfold rateCap;positivity
  refine ⟨fun _ => ⟨gate_pos μ _ c,fun i => (gate_sum ..).le⟩,hp,?_⟩
  intro X H hH hw hx hh m
  obtain ⟨Y,hy,h₁,h₂⟩ := advance μ B c τ hx hh hb hH
  have ht (i : Site L) : traffic X i ≤ 3 := (hh i).trans
    (by linarith only [hw,hCK,hp,mul_le_mul_of_nonneg_left (hb i).2 hC])
  refine ⟨Y,hy,h₁,?_⟩
  let Z := sail X (Flood.pulse μ (tag B τ) c)
  have hv : Flood.loss (Y*P μ m) (Z*P μ m) ≤ C*tollAt K b₂ c :=
    (contract Y Z (O:=fun _ => P μ m) (fun _ => P_sub ..)).trans ((Flood.flip Y Z).le.trans h₂)
  apply le_trans (add_le_add h₂ (via _ (Z*P μ m) _))
  have ha := tag_fee μ m c B τ hx ht (by norm_num)
  unfold Z at *
  unfold price
  linarith only [ha,hv]

end Dyson.Stride
