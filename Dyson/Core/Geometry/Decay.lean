module
public import Dyson.Core.Geometry.Pairing

/-! The overlap allowance of 2^(j/64) still leaves geometric decay. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

def multiplicity (j : ℕ) : ℝ := 2^(j/64)

theorem vol_width (j : ℕ) : vol (10*width j) ≤ vol 200 * multiplicity j ^ 3 := by
  have ht : (1:ℝ) ≤ multiplicity j := one_le_pow₀ (by norm_num)
  unfold vol
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold width; push_cast
  unfold multiplicity at *
  linarith

theorem decay_ratio (j : ℕ) : multiplicity j ^ 7 ≤ (9/8:ℝ)^j := by
  have hp : (2:ℝ)^7 ≤ (9/8:ℝ)^64 := by norm_num
  rw [multiplicity,← pow_mul,mul_comm, pow_mul]
  exact (pow_le_pow_left₀ (by norm_num) hp (j/64)).trans (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega))

theorem combined_rate (r j : ℕ) :
    price (width j) (radius r j)^2 * multiplicity j ≤
      (vol 200 / √r)^2 * ((3/4:ℝ)^j)^2 := by
  have hv := vol_pos 200
  have ht : 0 ≤ multiplicity j := by unfold multiplicity; positivity
  rw [price,div_pow,sq_sqrt (by positivity),radius,div_pow,sq_sqrt (by positivity)]
  push_cast
  have hh : vol (10 * width j)^2 * multiplicity j ≤
      vol 200 ^ 2 * (9/8:ℝ)^j := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vol_pos _).le (vol_width j) 2) ht).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (decay_ratio j) (sq_nonneg (vol 200)))
    exact le_of_eq (by ring)
  rw [div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans_eq
  rw [show (9/8:ℝ) = (3/4)^2*2 by norm_num,mul_pow,← pow_mul,mul_comm 2 j,pow_mul]
  by_cases he : r = 0
  · simp [he]
  field_simp

variable {α : Type}

theorem sum_charge (S : Finset α) (E : α → Point → ℝ) (c : α → Point) (r j : ℕ)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∑ i ∈ S, work (E i) (radius r j) (c i)^2 ≤ M * multiplicity j) :
    ∑ i ∈ S, charge (E i) (c i) r j ≤
      (69 * (vol 200 / √r) * √(S.card * M)) * (3/4:ℝ)^j := by
  have hv := vol_pos 200
  apply le_of_sq_le_sq _ (by positivity)
  refine (cs_sum S (fun i => charge (E i) (c i) r j)).trans ?_
  simp only [charge,mul_pow,← Finset.mul_sum]
  have hs := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (S.card:ℝ) * (69^2 * price (width j) (radius r j)^2) by positivity)
  have ht := mul_le_mul_of_nonneg_left (combined_rate r j)
    (show 0 ≤ 69^2 * S.card * M by positivity)
  rw [sq_sqrt (by positivity : 0 ≤ (S.card:ℝ)*M)]
  linarith

theorem sum_budget (S : Finset α) (E : α → Point → ℝ) (c : α → Point) (r n : ℕ)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ j ≤ n, ∑ i ∈ S, work (E i) (radius r j) (c i)^2 ≤ M * multiplicity j) :
    ∑ i ∈ S, budget (E i) (c i) r n ≤
      276 * (vol 200 / √r) * √(S.card * M) := by
  unfold budget
  rw [Finset.sum_comm]
  apply (sum_le_sum (fun j hj => sum_charge S E c r j hm (h j (Nat.le_of_lt_succ (mem_range.mp hj))))).trans
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (3/4:ℝ) ≠ 1)]
  have hp : 0 ≤ 69*(vol 200/√r)*√(S.card*M) :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (vol_pos _).le (sqrt_nonneg _))) (sqrt_nonneg _)
  have he : ((3/4:ℝ)^n.succ-1)/(3/4-1) ≤ 4 := by
    rw [div_le_iff_of_neg (by norm_num)]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) n.succ]
  exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by ring)

end Dyson.Core.Geometry
