module
public import Dyson.Lag.Norm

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

def multiply (p : ℝ) (F : Pool.Field L) : Pool.Field L := fun a x => p*F a x
theorem pair_mul (p : ℝ) (F G : Pool.Field L) :
    pair g hh (multiply p F) G = p*pair g hh F G := by
  simp only [pair,multiply,mul_assoc p,Avg.scale]

theorem form_mul (p : ℝ) (F : Pool.Field L) :
    form g hh (multiply p F) = p^2 * form g hh F := by
  simp only [form,size,rows,multiply,Link.row,Link.sqRow,← mul_sub,mul_pow,
    mul_left_comm (course g.p _ _ _ _) (p^2),← Finset.mul_sum,Avg.scale]
  ring

theorem exp_bound (hhalf : h ≤ 1/2) : 1/2 ≤ exp (-h) := by
  linarith [Real.add_one_le_exp (-h)]

def cutoff (g : Grid L s) (F : Pool.Field L) : Pool.Field L := fun a =>
  if Valid g a then F a else 0

theorem masked (hhalf : h ≤ 1/2) (hpos : 0 < h) (ht : form g hh F ≤ 1)
    (hL : (1-exp (-h))⁻¹ ≤ L) : Test g hh (cutoff g F) where
  masked a ha := ite_eq_right ha
  energy := by
    have h₁ := mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hh)))
      (size_nn g hh F)
    have h₂ := mul_le_mul_of_nonneg_right (exp_bound hhalf) (rows_nn g hh F)
    apply le_trans (b:=rows g hh F)
    · apply Avg.mono;intro u;unfold cutoff;split
      · exact le_rfl
      have hz := Link.row_nn g.p u.1.2 u.1.1 (F u.1) u.2
      simpa [Link.row,Link.sqRow] using hz
    unfold form at ht;linarith only [h₁,h₂,ht,rows_nn g hh F]
  size := by
    have h₁ := mul_nonneg (show 0 ≤ exp (-h)/2 by positivity) (rows_nn g hh F)
    have hz : 0 < 1-exp (-h) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    apply le_trans (b:=size g hh F)
    · apply Avg.mono;intro u;unfold cutoff;split
      · exact le_rfl
      simp [sq_nonneg]
    apply le_trans _ hL
    rw [inv_eq_one_div,le_div_iff₀ hz,mul_comm]
    exact (le_add_of_nonneg_right h₁).trans ht

end Dyson.Lag
