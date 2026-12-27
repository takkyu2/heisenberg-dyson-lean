module
public import Dyson.Stride.Ledger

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

abbrev Scheme (L : ℕ) := Play L → Site L → M (Site L)

def onGrid (g : Grid L s) (a : Play L) := a.1.length = g.n+g.n ∧ travel a.2 a.1 = a.2

def Works (g : Grid L s) (hh : 0 ≤ h) (C K ρ : ℝ) (n : ℕ) (width : ℝ)
    (F : Scheme L) := ∃ bill : Play L → ℕ → ℝ,
    (∀ a, onGrid g a → Piece g.p C n (F a) 0 0 width (bill a)) ∧
    ∀ m, g.lot hh (fun a => bill a m) ≤ sumFuel g.p ρ K n m

variable {g₀ : Grid L s} {E₁ E₂ : Scheme L}

theorem Works.mul (h₁ : Works g₀ hh C K ρ n width E₁)
    (h₂ : Works g₀ hh C K ρ N width' E₂) :
    Works g₀ hh C K ρ (n+N) (width+width') (fun a x => E₁ a x * E₂ a x) := by
  obtain ⟨e,he,hu⟩ := h₁
  obtain ⟨f,hf,hv⟩ := h₂
  refine ⟨fun a => join N (e a) (f a),fun a ha => (he a ha).follow (hf a ha),?_⟩
  intro m
  simp only [join,Avg.add]
  exact (add_le_add (hu _) (hv _)).trans_eq (add_fuel ..)

theorem Works.distance (h₁ : Works g₀ hh C K ρ n width E₁)
    (hw : width ≤ 1) (X : Play L → M (Site L)) (hx : ∀ a, onGrid g₀ a → cap (X a) C)
    (ht : ∀ a, onGrid g₀ a → ∀ i, traffic (X a) i ≤ 1) :
    g₀.lot hh (fun a => Flood.loss (sail (X a) (E₁ a)) (X a * P g₀.p n)) ≤
      sumFuel g₀.p ρ K n 0 := by
  obtain ⟨e,he,hu⟩ := h₁
  apply le_trans _ (hu 0)
  apply play_mono
  intro r hr B hb
  have ha : onGrid g₀ (r,B) := ⟨hr,hb⟩
  obtain ⟨Y,_,_,hy⟩ := (he _ ha).test (X (r,B)) 1 zero_le_one (by linarith)
    (hx _ ha) (by simpa [crowded] using ht _ ha) 0
  rw [P_zero,mul_one,add_zero] at hy
  exact (via _ Y _).trans hy

end Dyson.Stride
