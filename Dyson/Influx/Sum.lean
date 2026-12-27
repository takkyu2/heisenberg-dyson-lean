module
public import Dyson.Information.Reduction
public import Dyson.Gas.Weighted
public import Dyson.Bloch.Field

@[expose] public section
noncomputable section
namespace Dyson.Influx
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Thermal (heat spectral gap returnSum bondSum)
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}

def reference (s z : ℝ) (J : ℕ) (i : Site L) (r : Story L) :=
  ∑ j ∈ range J, z^(j+1)*heat (((j:ℝ)+1)*s-s/2) (disp r i)

def returns (s z : ℝ) (J : ℕ) :=
  ∑ j ∈ range J, z^(j+1)*heat (((j:ℝ)+1)*s) 0

def capacity (s : ℝ) := (1 + (2:ℝ)^(3/2:ℝ)*Bloch.coldSum) / s^(3/2:ℝ)
theorem capacity_pos (hs : 0 < s) : 0 < capacity s := by
  unfold capacity;have := Bloch.coldSum_pos;positivity

theorem heat_max (h : t ≤ s) (p : Cubic.Site) : |heat s p| ≤ heat t 0 := by
  simp only [heat,Dyson.Cubic.fourier,mode_zero,one_mul]
  apply mean_abs (intCube (by fun_prop)) (intCube (by fun_prop))
  refine Eventually.of_forall fun k => ?_
  simp only [abs_mul,abs_of_nonneg (spec_nn _ _)]
  exact (mul_le_of_le_one_left (spec_nn ..) (mode_abs ..)).trans (spectral_mono h _)

theorem disp_record (r : Story L) (h : i ∈ B) : disp (record B r) i = disp r i := by
  induction r generalizing B i with
  | nil => rfl
  | cons c r ih =>
    have h₀ : Gas.swap (seen B c) i = Gas.swap c i ∧ inc (seen B c) i = inc c i := by
      cases c with
      | none => exact ⟨rfl,rfl⟩
      | some a =>
        rw [seen];split
        next ha =>
          have hi : i ≠ a.1 := fun he => ha.1 (he ▸ h)
          have hj : i ≠ tip a := fun he => ha.2 (he ▸ h)
          exact ⟨(ha.fixAt h).symm,by simp [inc,hi,hj]⟩
        exact ⟨rfl,rfl⟩
    rw [record,disp,disp,h₀.1,h₀.2,ih (mem_send.mpr h)]

theorem reference_test (hs : 2 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) (J : ℕ) :
    Observable (capacity s) (reference (L:=L) s z J) := by
  refine ⟨fun i r => ?_,fun i B hi r => by simp only [reference,disp_record r hi]⟩
  have hp : 1 ≤ s/2 := by linarith
  have hm := Bloch.free_summable hp (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have hu := hm.sum_le_tsum (range J) (fun j _ =>
    mul_nonneg (by positivity) (Thermal.heat_origin_nonneg _))
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (hu.trans (le_trans (Bloch.half_le hs) ?_))
  · apply sum_le_sum; intro j _
    rw [abs_mul,abs_of_nonneg (pow_nonneg hz.1 _),one_pow,one_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)).trans
    exact heat_max (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) _
  unfold capacity
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Real.rpow_nonneg (by linarith) _)

end Dyson.Influx
