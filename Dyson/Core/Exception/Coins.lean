module
public import Dyson.Core.Exception.Compare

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

theorem missing (p : ι → ℝ) (U : Finset ι) {i : ι} (hi : i ∈ U) (x : ℝ) :
    Revelation.flip p U (fun S => if i ∈ S then 0 else x) = (1-p i)*x := by
  conv_lhs => rw [← insert_erase hi]
  rw [flip_split p _ (notMem_erase i U)]
  conv_rhs => rw [← flip_const p (U.erase i) ((1-p i)*x)]
  refine sum_congr rfl fun S hS => ?_
  have hs := notMem_mono (mem_powerset.mp hS) (notMem_erase i U)
  simp [hs]

def left (a : Lift α) (z w : ℝ) (T : Finset (Cycle a)) :=
  Revelation.flip (seed a z 0) (univ \ T) fun S => gain w (raw a (sites a (T ∪ S)))

def fare (a : Lift α) (w : ℝ) (i : α) := (1-w^2)*fixed a w i^2

theorem left_eq (hw : w ∈ Set.Ico (0:ℝ) 1) (a : Lift α) (z : ℝ) (T : Finset (Cycle a)) :
    left a z w T = ∑ i, if orbit a i ∈ T then 0 else
      (1-z^(length a (orbit a i)))*fare a w i := by
  simp only [left,Revelation.flip,cost_split hw (sites_closed a _),Finset.mul_sum,mem_sites,mem_union]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : orbit a i ∈ T
  · simp [hi]
  simp only [hi,false_or,ite_false]
  have ht : orbit a i ∈ univ \ T := by simp [hi]
  simpa only [Revelation.flip,seed,zero_mul,Real.exp_zero,mul_one,fare] using
    missing (seed a z 0) _ ht (fare a w i)

theorem left_compare (hz : z ∈ Set.Ico (0:ℝ) 1) (a : Lift α) (T : Finset (Cycle a)) :
    left a (z^2) z T ≤ 2*left a z z T := by
  rw [left_eq hz,left_eq hz,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · simp
  rw [← mul_assoc,← pow_mul,Nat.mul_comm,pow_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1-z^length a (orbit a i))])
    (mul_nonneg (sub_nonneg.mpr (square_lt hz).2.le) (sq_nonneg _))

theorem left_pos (hz : z ∈ Set.Ico (0:ℝ) 1) (a : Lift α) (T : Finset (Cycle a)) :
    0 ≤ left a z z T := by
  rw [left_eq hz]; refine sum_nonneg fun i _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2.le))
    (mul_nonneg (sub_nonneg.mpr (square_lt hz).2.le) (sq_nonneg _))

end Dyson.Core.Exception
