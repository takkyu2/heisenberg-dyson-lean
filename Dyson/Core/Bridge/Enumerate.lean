module
public import Dyson.Core.Bridge.Extract

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}


attribute [local irreducible] choices book
set_option exponentiation.threshold 600

def tax (d : ℕ) := d^3*choices^4
def credit (d n : ℕ) := d^3*choices^(n+3)
def branches (d n : ℕ) := d^3*choices^(n+1)

theorem credit_pos (hd : 0 < d) (n : ℕ) : 0 < credit d n :=
  Nat.mul_pos (pow_pos hd _) (pow_pos choices_pos _)

theorem branches_pos (hd : 0 < d) (n : ℕ) : 0 < branches d n :=
  Nat.mul_pos (pow_pos hd _) (pow_pos choices_pos _)

theorem credit_step (d n : ℕ) :
    credit d (n+1) * branches d (n+1) = credit d n * credit d n := by
  simp only [credit,branches,mul_mul_mul_comm (d^3) _ (d^3),← pow_add]
  rw [show n+1+3+(n+1+1) = n+3+(n+3) by omega]

omit [NeZero L] in
theorem options (hd : 0 < d) (x : Site L) (n : ℕ) :
    (ball x (rangeAt d n)).card ≤ branches d n := by
  have he : 2*rangeAt d n+1 ≤ d * (41*stride n) := by
    have h := hd.trans_le (unit_size d n)
    rw [mul_left_comm d 41]
    unfold rangeAt unitAt at *; omega
  apply (ball_bound x _).trans
  apply (Nat.pow_le_pow_left he 3).trans
  rw [mul_pow,branches]
  apply Nat.mul_le_mul_left
  rw [mul_pow,pow_succ' choices]
  have ht : 41^3 ≤ choices := by unfold choices; decide
  have hu : stride n ^ 3 ≤ choices^n := by
    unfold stride choices
    rw [← pow_mul,← pow_mul]; exact pow_le_pow_right₀ (by decide) (by omega)
  exact Nat.mul_le_mul ht hu

omit [NeZero L] in
theorem initial_book (x : Site L) (d : ℕ) : (book d 0 x).card ≤ choices := by
  rw [book]
  refine (card_insert_le _ _).trans ?_
  have he := card_image_le (f := fun S : Finset (Site L) => (S,(∅ : Finset (Site L))))
    (s := (ball x 41).powersetCard 6)
  rw [card_powersetCard] at he
  exact (Nat.add_le_add_right (he.trans ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (ball_bound x 41) 6))) 1).trans (by unfold choices; decide)

omit [NeZero L] in
theorem book_size (hd : 0 < d) (x : Site L) (n : ℕ) :
    (book d n x).card * credit d n ≤ tax d ^ (2^n) := by
  induction n generalizing x with
  | zero =>
    apply (Nat.mul_le_mul_right _ (initial_book x d)).trans
    rw [pow_zero,pow_one,credit,tax,mul_left_comm,
      show 0+3 = 3 by rfl,← pow_succ']
  | succ n ih =>
    let F := fun y => (book d n x ×ˢ book d n y).image (fun t => stack t.1 t.2)
    let B := ball x (rangeAt d (n+1))
    rw [book]
    have hg (y : Site L) : (F y).card * credit d (n+1) * branches d (n+1) ≤
        tax d^(2^(n+1)) := by
      have hc : (F y).card ≤ (book d n x).card * (book d n y).card :=
        card_image_le.trans_eq (card_product _ _)
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans
      rw [mul_assoc,credit_step,mul_mul_mul_comm,pow_succ,show 2^n*2=2^n+2^n by omega,pow_add]
      exact Nat.mul_le_mul (ih x) (ih y)
    apply le_of_mul_le_mul_right _ (branches_pos hd (n+1))
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_biUnion_le (s := B) (t := F)))).trans
    rw [Finset.sum_mul,Finset.sum_mul]
    apply (sum_le_card_nsmul B _ _ (fun y _ => hg y)).trans
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (options hd _ _)

omit [NeZero L] in
theorem book_bound (hd : 0 < d) (x : Site L) (n : ℕ) :
    (book d n x).card ≤ tax d ^ (2^n) :=
  (Nat.le_mul_of_pos_right _ (credit_pos hd _)).trans (book_size hd _ _)

end Dyson.Core.Bridge
