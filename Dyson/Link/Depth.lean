module
public import Dyson.Link.Gradient

@[expose] public section
noncomputable section
namespace Dyson.Link
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Core.Network (M)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open Dyson.Growth (radius factor)
open Dyson.Ramp (width)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}
variable {f v E : Site L → ℝ} {z q p : ℝ} {U V : M (Site L)}
variable {A : Site L → Prop} {α : Type}

open Dyson.Core.Extension (freq stretch billAt budget billAt_sum billAt_pos)
open Dyson.Core.Sizing (index)

theorem freq_le (j : ℕ) : freq j ≤ 1 := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    rw [freq,Arch.safeRate]
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by decide))
    rw [pow_one] at h;linarith

theorem freq_root (j : ℕ) : freq j ≤ √(√(freq j)) := by
  have h := freq_le j
  have hp := Extension.freq_nn j
  have he : freq j ≤ √(freq j) := le_sqrt_of_sq_le (by nlinarith)
  exact he.trans (sqrt_le_sqrt he)

theorem zone_bill (s : ℝ) (j : ℕ) :
    (lengthAt s j:ℝ) ≤ width s * stretch 0 j := by
  have h : (1:ℝ) ≤ 1024*Bridge.blockSize 0 := by
    have : (100:ℝ) ≤ Bridge.blockSize 0 := by exact_mod_cast Bridge.block_min 0
    linarith
  apply le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h)
  unfold lengthAt stretch Extension.radius Bridge.rangeAt Bridge.unitAt
  push_cast;ring_nf;exact le_rfl

def fee (g : Grid L s) (a : Play L) (x : Site L) := one (Well g a)*(zone g a x:ℝ)

theorem fee_nn (g : Grid L s) (a : Play L) (x : Site L) : 0 ≤ fee g a x :=
  mul_nonneg (one_nn _) (Nat.cast_nonneg _)

theorem Frame.power (hc : Frame g hh C) (x : Site L) {n : ℕ} (hn : n ≠ 0) :
    g.lot hh (fun a => fee g a x ^ n) ≤ (width s:ℝ)^n * Extension.budget 0 n := by
  let T := range (index L+1)
  have he (a : Play L) : fee g a x ^ n ≤
      ∑ j ∈ T, (lengthAt s j:ℝ)^n * one (depth g a x = j) := by
    have hp (j) : 0 ≤ (lengthAt s j:ℝ)^n * one (depth g a x = j) :=
      mul_nonneg (by positivity) (one_nn _)
    by_cases hw : Well g a
    · apply le_trans _ (single_le_sum (f:=fun j => (lengthAt s j:ℝ)^n * one (depth g a x = j))
        (fun j _ => hp j) (show depth g a x ∈ T from
          mem_range.mpr (Nat.lt_succ_of_le (level hw x).1)))
      simp [fee,Ledger.one,hw,zone]
    simpa [fee,Ledger.one,hw,hn] using (sum_nonneg (s:=T) fun j _ => hp j)
  apply ((g.lot hh).mono he).trans
  rw [Avg.sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((billAt_sum 0 n).sum_le_tsum T (fun j _ => billAt_pos 0 n j))
    (by positivity : 0 ≤ (width s:ℝ)^n))
  rw [Finset.mul_sum]
  apply sum_le_sum;intro j hj
  rw [Avg.scale,billAt,← mul_assoc,← mul_pow]
  have hu := hc.depth_bound (Nat.le_of_lt_succ (mem_range.mp hj)) x
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (zone_bill s j) _)
    (hu.trans (freq_root j)) (Avg.ge _ fun _ => one_nn _)
    (by unfold stretch;positivity)

end Dyson.Link
