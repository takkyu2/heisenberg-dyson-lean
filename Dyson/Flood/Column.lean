module
public import Dyson.Flood.Alias

@[expose] public section
noncomputable section
namespace Dyson.Flood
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
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}

theorem route_act (μ : Mesh L) (B : SetL L) (c : Tick L) (i : Site L) (f : Site L → ℝ) :
    ∑ j, f j * gate μ B c j i = f i + ∑ a : Edge L, rate μ B c a *
      (f (Gas.swap (some a) i) - f i) := by
  rw [← rate_act]
  exact sum_congr rfl fun j _ => by rw [gate_symm,mul_comm]

theorem difference (μ : Mesh L) (B D : SetL L) (c : Tick L) (i : Site L)
    (f : Site L → ℝ) (h : ∀ a, |f (Gas.swap (some a) i) - f i| ≤ C*ends a i) :
    |(∑ j, f j*gate μ B c j i) - (∑ j, f j*gate μ D c j i)| ≤
      ∑ a, |rate μ B c a-rate μ D c a| *(C*ends a i) := by
  rw [route_act,route_act,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum;intro a _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

theorem edge_bound (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) C) (i : Site L) (a : Edge L) :
    |f (Gas.swap (some a) i)-f i| ≤ C*ends a i := by
  have hc : 0 ≤ C := (hf i).1.trans (hf i).2
  by_cases he : a.1 = i ∨ tip a = i
  · apply le_trans _ (le_mul_of_one_le_right hc (ends_iff a i he))
    exact abs_le.mpr ⟨by linarith [(hf (Gas.swap (some a) i)).1,(hf i).2],
      by linarith [(hf (Gas.swap (some a) i)).2,(hf i).1]⟩
  rw [Gas.swap,Equiv.swap_apply_of_ne_of_ne (Ne.symm (not_or.mp he).1)
    (Ne.symm (not_or.mp he).2),sub_self,abs_zero]
  exact mul_nonneg hc (ends_nn ..)

theorem variation (μ : Mesh L) (B : SetL L) (c : Tick L) (i : Site L)
    (τ : Equiv.Perm (Site L)) (h : ∀ x y, T x y ∈ Set.Icc (0:ℝ) C) :
    ∑ x, |(∑ j, T x j*gate μ (insert (τ x) B) c j i) -
      (∑ j, T x j*gate μ B c j i)| ≤ C*(24*μ.d+2*strike c i) := by
  apply le_trans (sum_le_sum fun x _ =>
    difference μ (insert (τ x) B) B c i (T x) (edge_bound (h x) i))
  rw [sum_comm]
  have hc := (h i i).1.trans (h i i).2
  apply le_trans (b:=∑ a, (4*μ.d + 2*Ledger.one (c=some a)) * (C*ends a i))
  · apply sum_le_sum;intro a _;rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (all_varies ..) (mul_nonneg hc (ends_nn ..))
  have he (a : Edge L) : (4*μ.d+2*Ledger.one (c=some a))*(C*ends a i) =
      C*(4*μ.d*ends a i + 2*(Ledger.one (c=some a)*ends a i)) := by ring
  simp only [he,← Finset.mul_sum,sum_add_distrib,sum_ends,strike]
  exact le_of_eq (by ring)

end Dyson.Flood
