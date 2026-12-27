module
public import Dyson.Core.Projector

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

/-! A finite geometric minorant for the Bose function.
The transition energy x is signed. No nondegeneracy is required. -/

open Real

def bose (N : ℕ) (y : ℝ) := ∑ k ∈ range N, exp (-((k:ℝ)+1)*y)
def price (N : ℕ) (y : ℝ) := ∑ k ∈ range N, ((k:ℝ)+1)*exp (-((k:ℝ)+1)*y)

theorem price_pos (N : ℕ) (y : ℝ) : 0 ≤ price N y := by
  unfold price; exact sum_nonneg fun _ _ => by positivity

theorem bose_pos (N : ℕ) (y : ℝ) : 0 ≤ bose N y := by
  unfold bose; exact sum_nonneg fun _ _ => (exp_pos _).le

theorem bose_geom (N : ℕ) (x : ℝ) : (exp x-1)*bose N x = 1-exp (-(N:ℝ)*x) := by
  induction N with
  | zero => simp [bose]
  | succ N ih =>
    rw [bose, sum_range_succ, mul_add, ← bose,ih,sub_mul,← exp_add,
      show x + -((N:ℝ)+1)*x = -(N:ℝ)*x by ring,Nat.cast_succ]
    ring

theorem tangent (N : ℕ) (x y : ℝ) :
    bose N y + (y-x)*price N y ≤ bose N x := by
  unfold bose price
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have he := mul_le_mul_of_nonneg_right
    (add_one_le_exp (((k:ℝ)+1)*(y-x))) (exp_pos (-((k:ℝ)+1)*y)).le
  rw [← exp_add,show ((k:ℝ)+1)*(y-x) + -((k:ℝ)+1)*y = -((k:ℝ)+1)*x by ring] at he
  exact le_trans (by ring_nf; exact le_rfl) he

theorem minorant (N : ℕ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (exp x-1)*(bose N y + (y-x)*price N y) ≤ 1 := by
  rcases le_total 0 x with hx|hx
  · exact (mul_le_mul_of_nonneg_left (tangent N x y)
      (sub_nonneg.mpr (one_le_exp_iff.mpr hx))).trans
      ((bose_geom N x).le.trans (sub_le_self _ (exp_pos _).le))
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (exp_le_one_iff.mpr hx))
      (add_nonneg (bose_pos N y) (mul_nonneg (sub_nonneg.mpr (hx.trans hy))
        (price_pos N y)))).trans zero_le_one

theorem overcharge (N : ℕ) (y : ℝ) :
    bose N y + y * price N y ≤ 2*bose N (y/2) := by
  have ht := tangent N (y/2) y
  linarith [bose_pos N y]

theorem level_pair (N : ℕ) {y : ℝ} (hy : 0 ≤ y) (a b c : ℝ) (hc : 0 ≤ c) :
    (bose N y + y*price N y) * ((exp a-exp b)*c) -
      price N y * ((a-b)*((exp a-exp b)*c)) ≤ exp b*c := by
  have h := mul_le_mul_of_nonneg_right (minorant N (a-b) hy) (mul_nonneg (exp_pos b).le hc)
  rw [one_mul] at h
  apply le_trans _ h
  conv_rhs => rw [← mul_assoc, mul_right_comm _ _ (exp b),sub_mul,← exp_add,sub_add_cancel]
  exact le_of_eq (by ring)

end Dyson.Bloch
