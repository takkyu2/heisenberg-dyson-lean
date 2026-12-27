module
public import Dyson.Stride.Dyadic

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

variable {τ₀ τ₁ : Equiv.Perm (Site L)}

def sectionAt (O : Site L → M (Site L)) (τ : Equiv.Perm (Site L)) : M (Site L) :=
  of fun x i => O x (τ x) i

theorem sail_at_eq (μ : Mesh L) (O : Site L → M (Site L)) (τ : Equiv.Perm (Site L)) :
    sail (mapAt μ 0 τ) O = sectionAt O τ := by ext i j;exact sail_at ..

theorem pay_prod {l r f g b : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hf : f ∈ Set.Icc (0:ℝ) b)
    (hg : g ∈ Set.Icc (0:ℝ) b) :
    f*g - l*r ≤ b*(|l-f|+|r-g|) := by
  have hb := hf.1.trans hf.2
  rcases le_total l f with h|h
  · have h₁ := mul_le_mul (show f-l ≤ |l-f| by linarith [neg_le_abs (l-f)])
      hg.2 hg.1 (abs_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (r-g)) hl
    linarith [mul_le_mul_of_nonneg_right (h.trans hf.2) (abs_nonneg (r-g))]
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (r-g)) hf.1
  linarith [mul_le_mul_of_nonneg_right h hr,mul_le_mul_of_nonneg_right hf.2 (abs_nonneg (r-g)),
    mul_nonneg hb (abs_nonneg (l-f))]

theorem intersection (μ : Mesh L) (O Q : Site L → M (Site L))
    (h₀ : cap (P μ n) C) (h₁ : cap (P μ m) C) (ho : ∀ x, Submarkov (O x))
    (hq : ∀ x, Submarkov (Q x)) (τ₀ τ₁ : Equiv.Perm (Site L)) :
    ∑ x, max (P μ (n+m) (τ₀ x) (τ₁ x) -
        (O x * (Q x)ᵀ) (τ₀ x) (τ₁ x)) 0 ≤
      C*(Flood.loss (sectionAt O τ₀) (mapAt μ n τ₀) + Flood.loss (sectionAt Q τ₁) (mapAt μ m τ₁)) := by
  have hc := (h₀ 0 0).1.trans (h₀ 0 0).2
  rw [Flood.loss,Flood.loss,← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum;intro x _
  rw [← P_mul,Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  apply max_le _ (mul_nonneg hc (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)))
  rw [← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum; intro i _
  rw [Flat.symmetry μ m i]
  exact pay_prod ((ho x).nonneg ..) ((hq x).nonneg ..) (h₀ _ _) (h₁ _ _)

end Dyson.Stride
