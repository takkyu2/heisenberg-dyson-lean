module
public import Dyson.Stride.Tick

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

def tab (μ : Mesh L) (C K : ℝ) (B : SetL L) (b : Site L → ℝ) :
    Story L → ℕ → ℝ
  | [] => fun _ => 0
  | c::r => join r.length (price μ C K B b c)
      (tab μ C K (send B c) (credit μ K b c) r)

def stretch (μ : Mesh L) (C K : ℝ) (n : ℕ) :=
  n * (C*(rateCap K*μ.d)) + C*K

theorem normal (μ : Mesh L) (C K : ℝ) (B : SetL L) (b : Site L → ℝ) (r : Story L) :
    Piece μ C r.length (fun _ => course μ B r) 0 0 0 (tab μ 0 K B b r) := by
  induction r generalizing B b with
  | nil => simpa only [List.length_nil,empty,tab] using zero μ C 0
  | cons c r ih =>
    have he : price μ 0 K B b c = price μ 0 K B 0 c := by funext; simp [price]
    simpa only [tab,he,front,List.length_cons,zero_add,Nat.add_comm 1] using
      (ordinary μ C K B c).follow (ih (send B c) (credit μ K b c))

theorem mark (μ : Mesh L) (hC : 0 ≤ C) (hCK : C*K ≤ 1) (B : SetL L)
    (τ : Equiv.Perm (Site L)) (hb : Range K b₂) (r : Story L) :
    Piece μ C r.length (fun x => course μ (tag B τ x) r) b₂ 0
      (stretch μ C K r.length) (tab μ C K B b₂ r) := by
  induction r generalizing B τ b₂ with
  | nil => simpa only [List.length_nil,empty,tab,stretch,Nat.cast_zero,zero_mul,zero_add]
      using windup μ hC hb
  | cons c r ih =>
    have hk := (hb 0).1.trans (hb 0).2
    have he := (tagged μ B τ c hC hCK hb).follow (ih (send B c) (Gas.swap c * τ)
      (credit_range μ hk b₂ c))
    have hs : C*(rateCap K*μ.d)+stretch μ C K r.length = stretch μ C K (r.length+1) := by
      unfold stretch;push_cast;ring
    have ht (x : Site L) : send (tag B τ x) c = tag (send B c) (Gas.swap c * τ) x :=
      by simp [send,tag]
    simp only [List.length_cons,tab,front,ht]
    rw [hs,Nat.add_comm 1] at he
    exact he

end Dyson.Stride
