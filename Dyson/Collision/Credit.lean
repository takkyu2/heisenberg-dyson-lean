module
public import Dyson.Collision.Split

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

def entry (e : Site) (k : Wave) (a b : Site) :=
  first e k a * (1+2*e.1*((b.1:ℝ)-e.1))
def score (d : ℝ) (n : ℕ) (e : Site) (k : Wave) := play d n (entry e k) 0 e
def prize (d : ℝ) (e : Site) (k : Wave) : ℕ → ℝ
  | 0 => 0
  | n+1 => dampStep d k * prize d e k n + d*score d n e k

theorem score_eq (he : Both e) (n : ℕ) (d : ℝ) (k : Wave) :
    score d n e k = balance d n e k - Q*axialCost k*dampStep d k^n := by
  have ht : entry e k = fun a b =>
      (mode (a-e) k - mode (a-0) k) + 2*dipole e k a b := by
    funext a b;rw [entry,dipole,first,sub_zero];ring
  rw [score,ht,play_add,play_scale,play_sub,mode_play,mode_play]
  simp only [sub_zero,zero_sub,mode_zero,mode_neg,he.mode,balance,axialCost]
  ring

theorem prize_bound (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (hm : 1 ≤ m*d)
    (n : ℕ) (k : Wave) :
    |prize d e k n + n*d*Q*axialCost k*dampStep d k^(n-1)| ≤
      4*axialCost k*(n*d*budget (m*d) k + (min n m:ℕ)*d) := by
  have hi := (cost k).1
  have hq := (alpha hd hs k).1
  induction n with
  | zero => simp [prize]
  | succ n ih =>
    have ht : ((n+1:ℕ):ℝ)*d*Q*axialCost k*dampStep d k^(n+1-1) =
        dampStep d k*(n*d*Q*axialCost k*dampStep d k^(n-1)) +
          d*(Q*axialCost k*dampStep d k^n) := by
      cases n with
      | zero => simp;ring
      | succ n => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ];ring
    rw [prize,ht,score_eq he]
    rw [show ∀ x y z a b : ℝ, x*y+d*(a-b)+(x*z+d*b) = x*(y+z)+d*a by intros;ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul d,abs_of_nonneg hq,abs_of_nonneg hd]
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (alpha hd hs k).2).trans ih)
      (mul_le_mul_of_nonneg_left (budgeted hd hs he hm n k) hd)).trans ?_
    apply le_of_eq
    split
    next h =>
      rw [min_eq_left h.le,min_eq_left h];push_cast;ring
    next h =>
      rw [min_eq_right (not_lt.mp h),min_eq_right (by omega : m ≤ n+1)];push_cast;ring

def bonus (d : ℝ) (n : ℕ) (k : Wave) := prize d e₁ k n + prize d (-e₁) k n

theorem bonus_next (d : ℝ) (n : ℕ) (k : Wave) :
    bonus d (n+1) k = dampStep d k * bonus d n k +
      d*(score d n e₁ k + score d n (-e₁) k) := by
  rw [bonus,bonus,prize,prize];ring

theorem bonus_bound (hd : 0 ≤ d) (hs : 24*d ≤ 1) (hm : 1 ≤ m*d) (n : ℕ) (k : Wave) :
    |bonus d n k + 2*(n*d)*Q*axialCost k*dampStep d k^(n-1)| ≤
      8*axialCost k*(n*d*budget (m*d) k + m*d) := by
  have ha := prize_bound hd hs (Or.inl rfl : Both e₁) hm n k
  have hb := prize_bound hd hs (Or.inr rfl : Both (-e₁)) hm n k
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (min_le_right n m)) hd) (cost k).1
  rw [bonus,abs_le]
  constructor <;> linarith only [h,(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]

end Dyson.Collision
