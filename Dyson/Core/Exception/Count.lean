module
public import Dyson.Core.Exception.Budget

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
variable {t : Trial α Ω} (E : Experiment t)

theorem pair (z : ℝ) (f : Ω → Finset α → ℝ) :
    Ports.count t z ∅ f = ∑ r, t.wt r * duet (E.path r) z 0 (fun B _ => f r B) := by
  rw [count_part,sum_comm]
  simp only [forget,E.record,Finset.mul_sum]

theorem pay (hz : z ∈ Set.Ico (0:ℝ) 1) (f : Finset α → ℝ) :
    Ports.count t z ∅ (fun r B => f B * E.value z r B) =
    ∑ r, t.wt r * duet (E.path r) z 0 (fun B _ => f B * gain z (raw (E.path r) B)) := by
  rw [count_part]
  simp only [forget,Finset.mul_sum]
  rw [sum_comm (s:=univ (α:=Ω))]
  refine sum_congr rfl fun B _ => ?_
  have he := E.resample hz B
  rw [show (fun r => t.wt r * (part z (t.wire r) B * (f B*E.value z r B))) =
      fun r => f B*(t.wt r * (part z (t.wire r) B * E.value z r B))
      from funext fun _ => by ring,← Finset.mul_sum,he,Finset.mul_sum]
  exact sum_congr rfl fun r _ => by rw [E.record];ring

theorem halve (h : ℝ) : exp (-h) = exp (-(h/2))^2 := by
  rw [← Real.exp_nat_mul];norm_num;ring

theorem costs (hh : 0 < h) (x : ℝ) :
    Ports.count t (exp (-h)) ∅ (fun r B => high (2*x) B*E.value (exp (-h)) r B) ≤
    32*exp (-(h/2)*x) * Ports.count t (exp (-(h/2))) ∅ (E.value (exp (-(h/2)))) := by
  have he := pay E (ehalf (half_pos hh)) (fun _ => 1)
  simp only [one_mul] at he
  rw [pay E (ehalf hh),he,halve h,Finset.mul_sum]
  exact sum_le_sum fun r _ => (mul_le_mul_of_nonneg_left (large_cost (E.path r)
    (half_pos hh) x) (t.pos _)).trans_eq (mul_left_comm _ _ _)

include E in
theorem probs (hh : 0 < h) (x : ℝ) :
    Ports.count t (exp (-h)) ∅ (fun _ B => high (2*x) B) ≤
    2*exp (-(h/2)*x) * Revelation.norm t (exp (-(h/2))) := by
  rw [Revelation.norm,pair E,pair E (exp (-(h/2))),halve h,Finset.mul_sum]
  exact sum_le_sum fun r _ => (mul_le_mul_of_nonneg_left (large_mass (E.path r)
    (half_pos hh) x) (t.pos _)).trans_eq (mul_left_comm _ _ _)

end Dyson.Core.Exception
