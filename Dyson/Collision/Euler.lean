module
public import Dyson.Collision.Credit

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

theorem spec_add (t r : ℝ) (k : Wave) : spectral (t+r) k = spectral t k * spectral r k := by
  unfold spectral;rw [← exp_add];congr 1;ring

theorem first_error (hd : 0 ≤ d) (hs : 24*d ≤ 1) (k : Wave) :
    |dampStep d k - spectral d k| ≤ 144*d^2 := by
  have h : |-2*d*D k| ≤ 1 := by
    rw [abs_le];constructor <;> nlinarith only [hd,hs,den_le k,den_nn k]
  have hx : |-2*d*D k| ≤ 12*d := by
    rw [abs_le];constructor <;> nlinarith only [hd,den_le k,den_nn k]
  have ht := (abs_exp_sub_one_sub_id_le h).trans (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2 : _ ≤ (12*d)^2)
  rw [dampStep,spectral,abs_sub_comm,show ∀ a : ℝ, a-(1-2*d*D k) = a-1- -2*d*D k by intros;ring]
  exact ht.trans (le_of_eq (by ring))

theorem euler (hd : 0 ≤ d) (hs : 24*d ≤ 1) (n : ℕ) (k : Wave) :
    |dampStep d k^n - spectral (n*d) k| ≤ 144*n*d^2 := by
  induction n with
  | zero => simp [spectral]
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,spec_add]
    have h := abs_sub_le (dampStep d k^n * dampStep d k)
      (dampStep d k^n*spectral d k) (spectral (n*d) k*spectral d k)
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul _ (spectral d k),abs_of_nonneg (spec_nn _ _),
      abs_of_nonneg (pow_nonneg (alpha hd hs k).1 n)] at h
    have hx := (mul_le_of_le_one_left (abs_nonneg (dampStep d k-spectral d k))
      (pow_le_one₀ (alpha hd hs k).1 (alpha hd hs k).2 (n:=n))).trans (first_error hd hs k)
    have hy := (mul_le_of_le_one_right (abs_nonneg (dampStep d k^n-spectral (n*d) k))
      (spec_le hd k)).trans ih
    linarith only [h,hx,hy]

theorem lag_error (hd : 0 ≤ d) (hs : 24*d ≤ 1) (n : ℕ) (k : Wave) :
    |dampStep d k^(n-1) - spectral (n*d) k| ≤ (144*(n*d)+12)*d := by
  have h : |dampStep d k^(n-1)-dampStep d k^n| ≤ 12*d := by
    cases n with
    | zero => simpa using (by linarith : (0:ℝ) ≤ 12*d)
    | succ n =>
      rw [Nat.add_sub_cancel,pow_succ,← mul_one_sub,abs_mul,
        abs_of_nonneg (pow_nonneg (alpha hd hs k).1 n),
        abs_of_nonneg (sub_nonneg.mpr (alpha hd hs k).2)]
      apply (mul_le_of_le_one_left (sub_nonneg.mpr (alpha hd hs k).2)
        (pow_le_one₀ (alpha hd hs k).1 (alpha hd hs k).2)).trans
      rw [dampStep];nlinarith only [hd,den_le k]
  apply (abs_sub_le _ (dampStep d k^n) _).trans
  linarith only [h,euler hd hs n k]

def dust (t d : ℝ) := 24*t*(144*t+12)*d

theorem continuum (hd : 0 ≤ d) (hs : 24*d ≤ 1) (hm : 1 ≤ m*d) (n : ℕ) (k : Wave) :
    |bonus d n k + 2*(n*d)*Q*axialCost k*spectral (n*d) k| ≤
    8*axialCost k*(n*d*budget (m*d) k + m*d) + dust (n*d) d := by
  have ht := abs_sub_le (bonus d n k) (-(2*(n*d)*Q*axialCost k*dampStep d k^(n-1)))
    (-(2*(n*d)*Q*axialCost k*spectral (n*d) k))
  rw [neg_sub_neg,sub_neg_eq_add,sub_neg_eq_add] at ht
  apply ht.trans
  rw [abs_sub_comm _ (_*dampStep d k^_),← mul_sub,abs_mul]
  apply add_le_add (bonus_bound hd hs hm n k)
  unfold dust
  have hp := (cost k).1
  have hq : 0 ≤ Q := by linarith only [Q_interval.1]
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(n*d)*Q*axialCost k),mul_assoc (24*(_*_))]
  have hc : Q*axialCost k ≤ 12 := by
    nlinarith only [mul_le_mul (show Q ≤ 2 by linarith only [Q_interval.2])
      ((cost k).2.trans (den_le k)) hp (by norm_num : 0 ≤ (2:ℝ))]
  apply mul_le_mul _ (lag_error hd hs n k) (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (n:ℝ)*d by positivity)]

end Dyson.Collision
