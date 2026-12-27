module
public import Dyson.Flood.Fee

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

theorem ends_iff (a : Edge L) (i : Site L) (hi : a.1 = i ∨ tip a = i) :
    1 ≤ ends a i := by
  unfold ends;rw [Flat.one_zero,Flat.one_zero]
  split_ifs <;> norm_num;tauto

theorem varies (μ : Mesh L) (B : SetL L) (c : Tick L) (a : Edge L) (i : Site L) :
    |rate μ (insert i B) c a-rate μ B c a| ≤
      μ.d*ends a i + (μ.d + Ledger.one (c = some a))*strike c i := by
  have hn := μ.nn
  have hu := ends_nn a i
  have ho := Ledger.one_nn (c = some a)
  have hs : 0 ≤ strike c i := sum_nonneg (fun _ _ => mul_nonneg (Ledger.one_nn _) (ends_nn ..))
  by_cases he : seen (insert i B) c = seen B c
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (add_nonneg hn ho) hs))
    by_cases ha : a.1 = i ∨ tip a = i
    · apply le_trans _ (le_mul_of_one_le_right hn (ends_iff a i ha))
      simp only [rate,he];split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hh : Free (insert i B) a ↔ Free B a := by
      simp [Free,(not_or.mp ha).1,(not_or.mp ha).2]
    simp only [rate,he,hh,sub_self,abs_zero]
    exact mul_nonneg hn hu
  have h₁ : 1 ≤ strike c i := by
    cases c with
    | none => exact (he rfl).elim
    | some b =>
      rw [strike_some];apply ends_iff
      by_contra hb
      exact he (by simp [seen,Free,(not_or.mp hb).1,(not_or.mp hb).2];split <;> rename_i h <;> simp [h])
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hn hu))
  apply le_trans _ (le_mul_of_one_le_right (add_nonneg hn ho) h₁)
  unfold rate
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem all_varies (μ : Mesh L) (B : SetL L) (c : Tick L) (a : Edge L)
    (τ : Equiv.Perm (Site L)) :
    ∑ i, |rate μ (insert (τ i) B) c a-rate μ B c a| ≤ 4*μ.d + 2*Ledger.one (c = some a) := by
  rw [Equiv.sum_comp τ (fun i => |rate μ (insert i B) c a-rate μ B c a|)]
  apply le_trans (sum_le_sum fun i _ => varies μ B c a i)
  have he (a : Edge L) : ∑ i, ends a i = 2 := by
    simp [ends,Flat.one_zero,sum_add_distrib];norm_num
  have hs : ∑ i, strike c i ≤ 2 := by cases c <;> simp [strike_none,strike_some,he]
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,he]
  linarith [mul_le_mul_of_nonneg_left hs (add_nonneg μ.nn (Ledger.one_nn (c = some a)))]

end Dyson.Flood
