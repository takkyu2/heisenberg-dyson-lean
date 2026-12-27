module
public import Dyson.Flood.Rate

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

def base (μ : Mesh L) (B : SetL L) (c : Tick L) := 6*μ.d*census B + 2*occ c B

def addition (μ : Mesh L) (c : Tick L) := 4*μ.d*Fintype.card (Edge L) + 2*Screen.bill c

theorem cost_nn (μ : Mesh L) (B : SetL L) (c : Tick L) : 0 ≤ base μ B c := by
  have ho := occ_nn c B
  have := μ.hd
  unfold base;rw [census_eq];positivity

theorem addition_nn (μ : Mesh L) (c : Tick L) : 0 ≤ addition μ c := by
  have := μ.hd
  cases c <;> unfold addition Screen.bill <;> positivity

theorem base_bound (μ : Mesh L) (B : SetL L) (c : Tick L) :
    ∑ a, |rate μ B c a - μ.d| ≤ base μ B c := by
  by_cases he : seen B c = none
  · have hu (a : Edge L) :
        |rate μ B c a - μ.d| ≤ μ.d * occ (some a) B := by
      by_cases ha : Free B a
      · simp only [rate,he,ite_true,ha,sub_self,abs_zero];exact mul_nonneg μ.nn (occ_nn _ _)
      have hm : 1 ≤ occ (some a) B := by
        simp only [Free,not_and,not_not] at ha
        by_cases hx : a.1 ∈ B
        · simp [occ,Labels.seen,Ledger.one,hx];split <;> norm_num
        simp [occ,Labels.seen,Ledger.one,hx,ha hx]
      simp only [rate,he,ite_true,ite_eq_right ha,zero_sub,abs_neg,abs_of_nonneg μ.nn]
      exact le_mul_of_one_le_right μ.nn hm
    apply le_trans (sum_le_sum (fun a _ => hu a))
    rw [← Finset.mul_sum]
    have h₁ : ∑ a : Edge L, occ (some a) B = 6*census B := count_edges (fun i => Labels.seen i B)
    rw [h₁,base];linarith [occ_nn c B]
  have hv : 1 ≤ occ c B := by
    cases c with
    | none => exact (he rfl).elim
    | some a =>
      by_cases hx : a.1 ∈ B
      · simp [occ,Labels.seen,Ledger.one,hx];split <;> norm_num
      have hh : tip a ∈ B := by by_contra h;exact he (by simp [seen,Free,hx,h])
      simp [occ,Labels.seen,Ledger.one,hx,hh]
  have hh : Screen.bill c ≤ 1 := by cases c <;> norm_num [Screen.bill]
  apply le_trans (sum_le_sum (s:=univ) (fun a _ => abs_sub (rate μ B c a) μ.d))
  simp only [abs_of_nonneg (Ledger.one_nn _),abs_of_nonneg μ.nn,rate,ite_eq_right he,sum_add_distrib,
    single,sum_const,card_univ,nsmul_eq_mul]
  unfold base;rw [census_eq]
  linarith [μ.one,mul_nonneg μ.nn (Nat.cast_nonneg (α:=ℝ) B.card)]

end Dyson.Flood
