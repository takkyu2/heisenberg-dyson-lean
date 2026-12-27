module
public import Dyson.Flood.Fees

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

def credit (μ : Mesh L) (K : ℝ) (b : Site L → ℝ) (c : Tick L) (i : Site L) :=
  min K (max 0 (max (b i) (b (Gas.swap c i)) + 2*strike c i - 10000*μ.d))

def money (b : Site L → ℝ) := ∑ i, exp (b i)

def purse (b : Site L → ℝ) : Tick L → ℝ
  | none => 0
  | some a => exp (b a.1) + exp (b (tip a))

def leak (K : ℝ) (b : Site L → ℝ) (c : Tick L) (i : Site L) :=
  18 * exp (-K) * purse b c * strike c i

def Range (K : ℝ) (b : Site L → ℝ) := ∀ i, b i ∈ Set.Icc (0:ℝ) K

theorem credit_range (μ : Mesh L) (hK : 0 ≤ K) (b : Site L → ℝ) (c : Tick L) :
    Range K (credit μ K b c) := fun _ =>
  ⟨le_min hK (le_max_left ..),min_le_left ..⟩

theorem purse_nn (b : Site L → ℝ) (c : Tick L) : 0 ≤ purse b c := by
  cases c <;> simp only [purse] <;> positivity

theorem strike_nn (c : Tick L) (i : Site L) : 0 ≤ strike c i :=
  sum_nonneg fun _ _ => mul_nonneg (Ledger.one_nn _) (ends_nn ..)

theorem leak_nn (K : ℝ) (b : Site L → ℝ) (c : Tick L) (i : Site L) :
    0 ≤ leak K b c i :=
  mul_nonneg (mul_nonneg (by positivity) (purse_nn ..)) (strike_nn ..)

theorem total_strike (c : Tick L) : ∑ i, strike c i ≤ 2 := by
  cases c with
  | none => simp [strike_none]
  | some a =>
    simp only [strike_some,ends,Flat.one_zero,sum_add_distrib]
    simp;norm_num

theorem struck (hL : 3 ≤ L) (b : Site L → ℝ) (c : Tick L) (i : Site L) :
    (Gas.swap c i = i ∧ strike c i = 0) ∨
    (strike c i = 1 ∧ exp (max (b i) (b (Gas.swap c i))) ≤ purse b c) := by
  cases c with
  | none => exact .inl ⟨rfl,strike_none _⟩
  | some a =>
    rw [strike_some,ends,Flat.one_zero,Flat.one_zero,Gas.swap,purse]
    have hh := endpoints hL a
    by_cases hi : i = a.1
    · subst i;right;simp [hh.symm]; rw [max_def];split <;> linarith [exp_pos (b a.1),exp_pos (b (tip a))]
    by_cases hj : i = tip a
    · subst i;right;simp [hh]; rw [max_def];split <;> linarith [exp_pos (b a.1),exp_pos (b (tip a))]
    exact .inl ⟨Equiv.swap_apply_of_ne_of_ne hi hj,by simp [Ne.symm hi,Ne.symm hj]⟩

end Dyson.Reservoir
