module
public import Dyson.Core.Exception.Coins

@[expose] public section
noncomputable section
namespace Dyson.Core.Exception
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Revelation Dilute
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {a : Lift α} {B D : Finset α} {i j : α} {z w p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def high (x : ℝ) (B : Finset α) : ℝ := if x < B.card then 1 else 0

theorem high_pos (x : ℝ) (B : Finset α) : 0 ≤ high x B := by unfold high;split <;> simp

theorem high_color (x : ℝ) (hd : D ⊆ B) :
    high (2*x) B ≤ high x D + high x (B \ D) := by
  have he : ((B \ D).card:ℝ)+D.card = B.card := by exact_mod_cast card_sdiff_add_card_eq_card hd
  unfold high
  split_ifs <;> linarith

theorem ehalf (hh : 0 < h) : exp (-h) ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)⟩

theorem high_exp (hh : 0 < h) (x : ℝ) (B : Finset α) :
    (exp (-h)^2)^B.card * high x B ≤ exp (-h*x) * exp (-h)^B.card := by
  unfold high
  split
  · rename_i he
    rw [mul_one,pow_right_comm,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
      Real.exp_le_exp]
    push_cast
    nlinarith
  rw [mul_zero]
  positivity

def bill (a : Lift α) (z : ℝ) (x : ℝ) :=
  duet a (z^2) 0 (fun B D => high x D * gain z (raw a B))

theorem bill_eq (a : Lift α) (z x : ℝ) :
    bill a z x = ∑ T, ((z^2)^(sites a T).card * high x (sites a T)) * left a (z^2) z T := by
  simp only [bill,duet_eq,Revelation.flip,left,mul_left_comm (ticket _ _ _) (high _ _),
    ← Finset.mul_sum,mul_assoc]

theorem bill_le (a : Lift α) (hh : 0 < h) (x : ℝ) :
    bill a (exp (-h)) x ≤ 2*exp (-h*x)*duet a (exp (-h)) 0
      (fun B _ => gain (exp (-h)) (raw a B)) := by
  rw [bill_eq,duet_eq,Finset.mul_sum]
  refine sum_le_sum fun T _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (left_compare (ehalf hh) a T)
    (mul_nonneg (by positivity) (high_pos _ _))) ?_
  have ht := mul_le_mul_of_nonneg_right (high_exp hh x (sites a T))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (left_pos (ehalf hh) a T))
  exact ht.trans_eq (by unfold left; ring)

end Dyson.Core.Exception
