module
public import Dyson.Reservoir.Advance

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

/-- A time interval pays for two comparisons with the same intermediate array.
The residual free time m is arbitrary. -/
structure Piece (μ : Mesh L) (C : ℝ) (n : ℕ) (O : Site L → M (Site L))
    (b₀ b₁ : Site L → ℝ) (width : ℝ) (cost : ℕ → ℝ) : Prop where
  sub : ∀ x, Submarkov (O x)
  nn : 0 ≤ width
  test : ∀ (X : M (Site L)) (H : ℝ), 0 ≤ H → H + width ≤ 2 → cap X C → crowded X H C b₀ →
    ∀ m : ℕ, ∃ Y, cap Y C ∧ crowded Y (H+width) C b₁ ∧
      Flood.loss (sail X O) Y + Flood.loss (Y * P μ m) (X * P μ (n+m)) ≤ cost m

def join (n : ℕ) (f g : ℕ → ℝ) := fun m => f (n+m)+g m

theorem Piece.follow (ho : Piece μ C n O b₀ f₀ width cost₁)
    (hq : Piece μ C N Q f₀ f₁ width' cost₂) :
    Piece μ C (n+N) (fun x => O x * Q x) b₀ f₁ (width+width') (join N cost₁ cost₂) := by
  refine ⟨fun x => (ho.sub x).mul (hq.sub x),add_nonneg ho.nn hq.nn,?_⟩
  intro X H hH hw hx hh m
  obtain ⟨Y,hy,h₁,h₂⟩ := ho.test X H hH (by linarith [hq.nn]) hx hh (N+m)
  obtain ⟨Z,hz,h₃,h₄⟩ := hq.test Y (H+width) (add_nonneg hH ho.nn)
    (by rwa [add_assoc]) hy h₁ m
  rw [← add_assoc,← sail_join,Nat.add_assoc]
  refine ⟨Z,hz,h₃,?_⟩
  apply le_trans (add_le_add (via _ (sail Y Q) _) (via _ (Y * P μ (N+m)) _))
  unfold join
  linarith only [contract (sail X O) Y hq.sub,h₂,h₄]

theorem zero (μ : Mesh L) (C : ℝ) (b₀ : Site L → ℝ) :
    Piece μ C 0 (fun _ => 1) b₀ b₀ 0 (fun _ => 0) := by
  refine ⟨fun _ => Submarkov.one,le_rfl,?_⟩
  intro X H _ _ hx hh m
  simp only [add_zero,zero_add,sail_const,mul_one]
  exact ⟨X,hx,hh,by simp⟩

theorem windup (μ : Mesh L) (hC : 0 ≤ C) (hb : Range K b₂) :
    Piece μ C 0 (fun _ => 1) b₂ 0 (C*K) (fun _ => 0) := by
  have hK := (hb 0).1.trans (hb 0).2
  refine ⟨fun _ => Submarkov.one,mul_nonneg hC hK,?_⟩
  intro X H _ _ hx hh m
  refine ⟨X,hx,fun i => ?_,by simp [sail_const]⟩
  simp only [Pi.zero_apply,mul_zero,add_zero]
  exact (hh i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb i).2 hC))

end Dyson.Stride
