module
public import Dyson.Collision.Tilt

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

def balance (d : ℝ) (n : ℕ) (e : Site) (k : Wave) :=
  2*play d n (dipole e k) 0 e + (Q-1)*axialCost k*dampStep d k^n
def surplus (d : ℝ) (n : ℕ) (e : Site) (k : Wave) :=
  balance d n e k - 4*axialCost k*dampStep d k ^ n*restAt d n e

theorem balance_step (he : Both e) (n : ℕ) (d : ℝ) (k : Wave) :
    balance d (n+1) e k = dampStep d k * balance d n e k -
      4*axialCost k*d*sample d n e k := by
  rw [balance,balance,next,dipole_step he,play_sub,play_scale,play_scale,pow_succ,sample]
  ring

theorem surplus_start (he : Both e) (d : ℝ) (k : Wave) : surplus d 0 e k = 0 := by
  rw [surplus,balance,show restAt d 0 e = Gstar/2 from he.value,← Q_twoTag]
  change 2*dipole e k 0 e + _ - _ = 0
  unfold dipole;ring

theorem surplus_step (he : Both e) (d : ℝ) (n : ℕ) (k : Wave) :
    surplus d (n+1) e k = dampStep d k * surplus d n e k +
      4*axialCost k*d * (dampStep d k ^ (n+1) * chance d n e - sample d n e k) := by
  rw [surplus,surplus,balance_step he,restAt_next d n he,pow_succ];ring

theorem short (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (hn : n*d ≤ t) (k : Wave) :
    |surplus d n e k| ≤ 4*axialCost k*(n*d)*((2+6*t)*D k) := by
  have hx := (cost k).1
  have hz := den_nn k
  induction n with
  | zero => simp [surplus_start he]
  | succ n ih =>
    push_cast at hn
    have h : n*d ≤ t := by linarith
    rw [surplus_step he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (4*axialCost k*d),abs_of_nonneg (alpha hd hs k).1,
      abs_of_nonneg (by positivity : 0 ≤ 4*axialCost k*d)]
    have ht : (2+6*(n:ℝ)*d)*D k ≤ (2+6*t)*D k :=
      mul_le_mul_of_nonneg_right (by linarith) hz
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (alpha hd hs k).2).trans (ih h))
      (mul_le_mul_of_nonneg_left ((approx_mark hd hs he n k).trans ht) (by positivity))).trans ?_
    push_cast;apply le_of_eq;ring

theorem long (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (hm : m ≤ n) (k : Wave) :
    |balance d n e k| + 4*axialCost k*restAt d n e ≤
      |balance d m e k| + 4*axialCost k*restAt d m e := by
  have hx := (cost k).1
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    apply le_trans _ ih
    rw [balance_step he,restAt_next d n he]
    apply le_trans (add_le_add_left (abs_sub _ _) _)
    rw [abs_mul,abs_mul (4*axialCost k*d),abs_of_nonneg (alpha hd hs k).1,
      abs_of_nonneg (by positivity : 0 ≤ 4*axialCost k*d)]
    linarith only [mul_le_of_le_one_left (abs_nonneg (balance d n e k)) (alpha hd hs k).2,
      mul_le_mul_of_nonneg_left (sample_le hd hs he n k)
        (show 0 ≤ 4*axialCost k*d by positivity)]

theorem short_total (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e)
    (hn : n*d ≤ t) (k : Wave) :
    |balance d n e k| ≤ 4*axialCost k*(t*((2+6*t)*D k) + restAt d n e) := by
  have ht : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hd).trans hn
  have hx := (cost k).1
  have hz := den_nn k
  have hr := (rest_bounds hd hs he n).1
  have hv := (short hd hs he hn k).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
      (show 0 ≤ 4*axialCost k by positivity)) (by positivity))
  have hw : 4*axialCost k*dampStep d k^n*restAt d n e ≤ 4*axialCost k*restAt d n e :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (alpha hd hs k).1 (alpha hd hs k).2)) hr
  have hnn := pow_nonneg (alpha hd hs k).1 n
  rw [surplus,abs_le] at hv
  rw [abs_le];constructor <;> linarith only [hv,hw,
    show 0 ≤ 4*axialCost k*dampStep d k^n*restAt d n e by positivity,
    show 0 ≤ 4*axialCost k*restAt d n e by positivity]

def budget (u : ℝ) (k : Wave) := u*((2+6*u)*D k)+6000/√u

theorem budget_nn (ht : 0 ≤ t) (k : Wave) : 0 ≤ budget t k := by
  have := den_nn k;unfold budget;positivity

theorem budgeted (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (hm : 1 ≤ m*d)
    (n : ℕ) (k : Wave) :
    |balance d n e k| ≤ 4*axialCost k*(budget (m*d) k + if n < m then 1 else 0) := by
  have hx := (cost k).1
  split
  next h =>
    apply (short_total hd hs he (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr h.le) hd) k).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (rest_bounds hd hs he n).2
  next h =>
    rw [add_zero]
    have hl := long hd hs he (not_lt.mp h) k
    have hn := (rest_bounds hd hs he n).1
    have ht := short_total hd hs he (le_refl ((m:ℝ)*d)) k
    have hb := mul_le_mul_of_nonneg_left (rest_le hd hs he hm) hx
    have hu : 6000/√(m*d) = 2*(3000/√(m*d)) := by ring
    rw [budget,hu]
    linarith only [hl,ht,hb,mul_nonneg hx hn]

end Dyson.Collision
