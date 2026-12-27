module
public import Dyson.Core.Exception.Colored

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

theorem raw_pos (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : Closed a B) : 0 ≤ gain z (raw a B) := by
  rw [cost hz hb]
  exact mul_nonneg (sub_nonneg.mpr (square_lt hz).2.le) (sum_nonneg fun _ _ => sq_nonneg _)

theorem split (hz : z ∈ Set.Icc (0:ℝ) 1) (a : Lift α) (x : ℝ)
    {f : Finset α → ℝ} (hf : ∀ B, Closed a B → 0 ≤ f B) :
    duet a z 0 (fun B _ => high (2*x) B * f B) ≤
    2*duet a z 0 (fun B D => high x D * f B) := by
  refine le_trans (b:=duet a z 0 (fun B D =>
    high x D*f B + high x (B \ D)*f B)) (duet_mono a hz ?_) ?_
  · intro B hB D hD
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (high_color x (mem_filter.mp hD).2)
      (hf B (mem_filter.mp hB).2)
  have he := fair a z (fun B D => high x D*f B)
  simp only [duet,mul_add,sum_add_distrib] at he ⊢
  rw [he,two_mul]

theorem large_cost (a : Lift α) (hh : 0 < h) (x : ℝ) :
    duet a (exp (-h)^2) 0 (fun B _ => high (2*x) B * gain (exp (-h)^2) (raw a B)) ≤
      (32*exp (-h*x))*duet a (exp (-h)) 0 (fun B _ => gain (exp (-h)) (raw a B)) := by
  have hz := ehalf hh
  have hs := (square_lt hz)
  have hu : exp (-h)^2 ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  refine (split hu a x (fun _ hb => raw_pos hs hb)).trans ?_
  have ht : duet a (exp (-h)^2) 0 (fun B D => high x D * gain (exp (-h)^2) (raw a B)) ≤
      duet a (exp (-h)^2) 0 (fun B D => 8 * (high x D * gain (exp (-h)) (raw a B))) :=
    duet_mono _ hu fun B hB D _ => (mul_le_mul_of_nonneg_left
      (compare hz (mem_filter.mp hB).2) (high_pos x D)).trans_eq (mul_left_comm _ _ _)
  have he : duet a (exp (-h)^2) 0 (fun B D => 8 * (high x D * gain (exp (-h)) (raw a B))) =
      8*bill a (exp (-h)) x := by
    simp only [bill,duet,mul_left_comm (bet _ _ _ _ _) 8,← Finset.mul_sum]
  rw [he] at ht
  linarith [bill_le a hh x]

theorem large_mass (a : Lift α) (hh : 0 < h) (x : ℝ) :
    duet a (exp (-h)^2) 0 (fun B _ => high (2*x) B) ≤
      (2*exp (-h*x))*duet a (exp (-h)) 0 (fun _ _ => 1) := by
  have hs := square_lt (ehalf hh)
  have hb := split ⟨hs.1,hs.2.le⟩ a x (f:=fun _ => 1) (fun _ _ => zero_le_one)
  simp only [mul_one] at hb
  refine hb.trans ?_
  rw [marginal,marginal,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  simp only [mul_one]
  exact sum_le_sum fun B _ => high_exp hh x B

end Dyson.Core.Exception
