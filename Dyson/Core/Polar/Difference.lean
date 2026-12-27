module
public import Dyson.Core.Polar.Flat

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}


theorem ladder_bound {a b : ℕ → ℝ} {m : ℕ} {d : ℝ} (hd : 0 ≤ d) (hJ : 0 ≤ J)
    (ha : ∀ i ≤ m, |a i| ≤ d) (hb : ∀ i ≤ m, |b i| ≤ d)
    (hr : ∀ i ≤ m,
      w (J*(J+1)) (J-i) * (a i - a (i-1)) +
        w (J*(J+1)) (J-i-1) * (a i-a (i+1)) = 4*(a i-b i)) :
    J * |a m - a 0| ≤ 8*m*d := by
  have he (i : ℕ) (hi : i ≤ m) :
      |w (J*(J+1)) (J-i-1) * (a i - a (i+1))| ≤ 8*((i:ℝ)+1)*d := by
    have ht (k : ℕ) (hk : k ≤ m) : |4*(a k - b k)| ≤ 8*d := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      linarith [abs_sub (a k) (b k),ha k hk,hb k hk]
    induction i with
    | zero =>
      have hh := hr 0 hi
      rw [Nat.cast_zero,sub_zero,w,sub_self,zero_mul,zero_add] at hh
      rw [Nat.cast_zero,sub_zero,hh,zero_add,mul_one]
      exact ht _ hi
    | succ i ih =>
      have hh := hr (i+1) hi
      rw [Nat.add_sub_cancel,Nat.cast_succ,← sub_sub,← neg_sub (a i) (a (i+1)),
        mul_neg,neg_add_eq_sub] at hh
      rw [Nat.cast_succ,← sub_sub,sub_eq_iff_eq_add.mp hh]
      apply (abs_add_le _ _).trans
      linarith [ht (i+1) hi,ih (by omega)]
  by_cases hm : J ≤ m
  · have ho := mul_le_mul_of_nonneg_left ((abs_sub (a m) (a 0)).trans
      (add_le_add (ha m le_rfl) (ha 0 (Nat.zero_le _)))) hJ
    nlinarith [mul_le_mul_of_nonneg_right hm hd]
  push Not at hm
  have hf (i : ℕ) (hi : i ≤ m) : J * |a i-a 0| ≤ 8*i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hl : (i:ℝ) < J := (show (i:ℝ) < m by exact_mod_cast (show i < m by omega)).trans hm
      have hg := he i (by omega)
      rw [abs_mul,w,show J*(J+1)-(J-i-1)*(J-i-1+1) =
        ((i:ℝ)+1)*(2*J-i) by ring,abs_of_pos (mul_pos (by positivity) (by linarith))] at hg
      have hu : (2*J-i)*|a i-a (i+1)| ≤ 8*d := by
        apply (mul_le_mul_iff_right₀ (show 0 < (i:ℝ)+1 by positivity)).mp
        convert hg using 1 <;> ring
      have ht := mul_le_mul_of_nonneg_left (abs_sub_le (a (i+1)) (a i) (a 0)) hJ
      rw [abs_sub_comm (a (i+1)) (a i)] at ht
      rw [Nat.cast_succ]
      linarith [ih (by omega),mul_le_mul_of_nonneg_right (show J ≤ 2*J-i by linarith)
        (abs_nonneg (a i-a (i+1)))]
  exact hf _ le_rfl

set_option maxHeartbeats 500000 in
theorem high_difference (hs : 0 ≤ s) (hq : joint L s r q ≠ 0) :
    radius r * |kZ L s r q - high L s r q| ≤ 8*(radius r-q)*load L s r q := by
  obtain ⟨hj,hr,⟨n,hn,hc⟩,_⟩ := ladder_classification (joint_shift L s r)
    (joint_bound L s r) hq
  have hl (i : ℕ) (hi : i ≤ n) : load L s (r) (radius r-i) = load L s r q := by
    have hw : joint L s r (radius r-i) = joint L s r q := by
      rw [show radius r-i = q+↑(n-i) by rw [Nat.cast_sub hi]; linarith]
      exact hc _ (by omega)
    rw [load_flat L hs _ (radius r-i),load_flat L hs _ q,hw]
  have hd := ladder_bound (m:=n) (a := fun i => kZ L s r (radius r-i))
    (b := fun i => kY L s r (radius r-i)) (load_nonneg L hs r q) hj
    (fun i hi => (load_bounds L hs _ _).2.1.trans_eq (hl i hi))
    (fun i hi => (load_bounds L hs _ _).2.2.1.trans_eq (hl i hi)) (by
      intro i _
      rw [← hr,Nat.cast_add,Nat.cast_one,← sub_sub]
      have he := kZ_eq L hs r (radius r-i)
      cases i with
      | zero =>
        simp only [Nat.cast_zero,sub_zero,show w r (radius r) = 0 from sub_eq_zero.mpr hr,
          zero_mul,zero_add] at he ⊢
        exact he
      | succ i =>
        rw [Nat.cast_sub (by omega),Nat.cast_one,show radius r - ((↑(i+1):ℝ)-1) = radius r - ↑(i+1) + 1 by ring]
        exact he)
  rw [high,ite_eq_right hq]
  rw [Nat.cast_zero,sub_zero,show radius r-n=q by linarith] at hd
  rw [show radius r-q=n by linarith]
  exact hd

end Dyson.Core.Polar
