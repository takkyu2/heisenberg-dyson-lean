module
public import Dyson.Contact.Opposite

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

open NormedSpace in
theorem shift (s h : ℝ) (L : ℕ) [NeZero L] :
    NormedSpace.exp (torusOp L s h) = field (Site L) h * NormedSpace.exp (torusOp L s 0) := by
  have ha : Commute (Mz (Site L)) (torusOp L s 0) := by
    rw [MeasureSpin.zero_op]
    apply Commute.smul_right
    change _*_ = _*_
    rw [exchange,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl (fun e _ => (Mz_commute ..).eq)
  have he : torusOp L s h = (h:ℂ) • Mz (Site L) + torusOp L s 0 := by
    simp [torusOp,exponentOp]
  rw [he,Matrix.exp_add_of_commute _ _ (ha.smul_left _),field_exp]

theorem diagonal_law (hs : 0 ≤ s) (h : ℝ) (f : Spin (Site L) → ℝ) :
    vacuum (Edge L) s * (trace (NormedSpace.exp (torusOp L s h) * rd f)).re =
      fieldZ L s h * ∑ σ, spinLaw s h σ * f σ := by
  let k (σ : Spin (Site L)) := Real.exp (h*mag σ)*f σ
  have he : rd f * field (Site L) h = rd k := by
    rw [rd,field,diagonal_mul_diagonal]
    simp [rd,k,mul_comm,Complex.ofReal_exp]
  have ht := MeasureSpin.diag_average hs k
  rw [div_eq_iff (trExp_pos (torusOp_hermitian ..)).ne'] at ht
  rw [trace_mul_comm,shift,← mul_assoc,he,rd,ht]
  simp only [Finset.sum_mul,Finset.mul_sum,spinLaw,zero_mul,Real.exp_zero,mul_one,k]
  apply sum_congr rfl;intro σ _
  rw [fieldZ_trace L hs 0]
  have hv : vacuum (Edge L) s ≠ 0 := Real.exp_ne_zero _
  have hm := (trExp_pos (torusOp_hermitian L s 0)).ne'
  have hh := (fieldZ_positive (L:=L) hs h).ne'
  field_simp

theorem down_le (hs : 0 ≤ s) (h : ℝ) (x y : Site L) :
    ∑ σ : Spin (Site L), spinLaw s h σ * diff x y σ ≤
      (avoidProb L s h x+avoidProb L s h y)/2 := by
  rw [HalfPlane.avoidProb_spin hs,HalfPlane.avoidProb_spin hs,← mul_add,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),← sum_add_distrib]
  apply sum_le_sum;intro σ _
  have := spinLaw_pos hs h σ
  cases hx : σ x <;> cases hy : σ y <;> simp [diff,Ledger.one,hx,hy,down];linarith

end Dyson.Contact
