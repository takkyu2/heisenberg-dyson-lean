module
public import Dyson.Lag.Power

@[expose] public section
noncomputable section
namespace Dyson.Lag
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Pool
open Dyson.Core.Ledger (one_le one_nn)
open Dyson.Drag (wind)
open Dyson.Flood (course backwards)
open Dyson.Link (row dir Valid Sample)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v : Site L → ℝ} {z : ℝ} {α : Type}
variable {F G H : Pool.Field L}

def waste (s h : ℝ) (L : ℕ) :=
  √((1-exp (-h))⁻¹)*√(√(2*Ramp.loss L)*√(big s))

theorem waste_zero (s h : ℝ) : Tendsto (waste s h) atTop (𝓝 0) := by
  simpa only [mul_zero,Real.sqrt_zero,zero_mul] using!
    ((((Ramp.loss_top.const_mul 2).sqrt).mul_const (√(big s))).sqrt).const_mul
      (√((1-exp (-h))⁻¹))

theorem omitted (hs : Sample g hh C) :
    roots g hh (fun u => (Ledger.one (¬ Valid g u.1)*advance g.p u.1 u.2)^2) ≤
    √(2*Ramp.loss L)*√(big s) := by
  let A := fun u : Location L => Ledger.one (¬ Valid g u.1)
  let D := fun u : Location L => advance g.p u.1 u.2
  have ha (u : Location L) : A u^2 = A u := by unfold A Ledger.one;split <;> simp
  have ht : roots g hh (fun u => (A u)^2) ≤ 2*Ramp.loss L := by
    simp only [ha,roots_site,A,Avg.const]
    exact hs.rare
  have hd : roots g hh (fun u => (D u^2)^2) ≤ big s := by
    simp only [← pow_mul,Nat.reduceMul];exact fourth hs
  have hn := schwarz (roots g hh) A (fun u => D u^2) ht hd
  simp only [mul_pow,show ∀ u : Location L, Ledger.one (¬ Valid g u.1)^2 = A u from ha]
  exact hn

theorem missing (hs : Sample g hh C) (hp : 0 < h) (ht : form g hh F ≤ 1) :
    |pair g hh F (advance g.p)-pair g hh (cutoff g F) (advance g.p)| ≤ waste s h L := by
  have h₁ := mul_nonneg (show 0 ≤ exp (-h)/2 by positivity) (rows_nn g hh F)
  have hz : 0 < 1-exp (-h) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he : size g hh F ≤ (1-exp (-h))⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ hz,mul_comm]
    exact (le_add_of_nonneg_right h₁).trans ht
  rw [pair,pair,← Avg.sub]
  apply (Avg.abs_le _ _).trans
  apply le_trans (b:=roots g hh fun u => |F u.1 u.2| *
    |Ledger.one (¬Valid g u.1)*advance g.p u.1 u.2|)
  · apply Avg.mono;intro u
    by_cases hv : Valid g u.1 <;> simp [cutoff,hv,Ledger.one,abs_mul]
  unfold waste
  apply schwarz
  · simp only [sq_abs];exact he
  simp only [sq_abs];exact omitted hs

end Dyson.Lag
