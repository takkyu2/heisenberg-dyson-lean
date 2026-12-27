module
public import Dyson.Core.Geometry.Witness
public import Dyson.Core.Exposure.Packing

/-! Counting the binary witnesses. A factor depending on the depth
is retained on the left to pay for the outermost choice. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset
attribute [local irreducible] ball witnesses

def choices : ℕ := 2^512

attribute [local irreducible] choices
set_option exponentiation.threshold 600

theorem choices_pos : 0 < choices := by unfold choices; positivity

variable {L : ℕ}

theorem nodes (x : Site L) (n : ℕ) :
    (ball x (spanAt n)).card ≤ choices^(n+1) := by
  have he : 2*spanAt n+1 ≤ 41 * stride n := by unfold spanAt; have := stride_ge n; omega
  apply (ball_bound x _).trans
  apply (Nat.pow_le_pow_left he 3).trans
  rw [mul_pow,pow_succ choices]
  have ht : 41^3 ≤ choices := by unfold choices; decide
  have hu : stride n ^ 3 ≤ choices^n := by
    unfold stride choices
    rw [← pow_mul,← pow_mul]; exact pow_le_pow_right₀ (by decide) (by omega)
  rw [mul_comm (choices^n)]
  exact Nat.mul_le_mul ht hu

theorem leaf_count (x : Site L) : (witnesses 0 x).card ≤ choices := by
  rw [witnesses,card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (ball_bound x 24) 6).trans
    (by unfold choices; decide))

theorem witness_cost (x : Site L) (n : ℕ) :
    (witnesses n x).card * choices^(n+3) ≤ choices^(4*2^n) := by
  induction n generalizing x with
  | zero =>
    apply (Nat.mul_le_mul_right _ (leaf_count x)).trans
    exact le_of_eq (by rw [show 4*2^0 = 0+3+1 by decide,pow_succ' choices (0+3)])
  | succ n ih =>
    let F := fun y => (witnesses n x ×ˢ witnesses n y).image (fun t => t.1 ∪ t.2)
    let B := ball x (spanAt (n+1))
    rw [witnesses]
    have hg (y : Site L) : (F y).card * choices^((n+1)+3) * choices^((n+1)+1) ≤
        choices^(4*2^(n+1)) := by
      have hc : (F y).card ≤ (witnesses n x).card * (witnesses n y).card :=
        card_image_le.trans_eq (card_product _ _)
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans
      rw [mul_assoc,← pow_add,show n+1+3+(n+1+1) = (n+3)+(n+3) by omega,pow_add,
        mul_mul_mul_comm,show 4*2^(n+1) = 4*2^n+4*2^n by rw [pow_succ]; ring,pow_add choices (4*2^n) (4*2^n)]
      exact Nat.mul_le_mul (ih x) (ih y)
    apply le_of_mul_le_mul_right _ (pow_pos choices_pos ((n+1)+1))
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_biUnion_le (s := B) (t := F)))).trans
    rw [Finset.sum_mul,Finset.sum_mul]
    apply (sum_le_card_nsmul B _ _ (fun y _ => hg y)).trans
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (nodes _ _)

theorem witness_count (x : Site L) (n : ℕ) : (witnesses n x).card ≤ (choices^4)^(2^n) := by
  rw [← pow_mul]
  exact (Nat.le_mul_of_pos_right _ (pow_pos choices_pos (n+3))).trans (witness_cost _ _)

end Dyson.Core.Geometry
