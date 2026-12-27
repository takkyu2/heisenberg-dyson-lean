module
public import Dyson.Core.Pointed.Junction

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

def fixed (a : Lift α) (z : ℝ) := Arc.potential z (raw a ∅)
theorem walk (hz : z ∈ Set.Ico (0:ℝ) 1) (a : Lift α) (i : α) :
    fixed a z i - z*fixed a z (a.perm i) = d a i := by
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,raw_mul,raw_drift,step,
    notMem_empty,ite_false,fixed] using congrFun (bellman hz (raw_sub a ∅)) i

theorem keep (hb : Closed a B) (i : α) : a.perm i ∈ B ↔ i ∈ B := by
  conv_lhs => rw [← show B.image a.perm = B from hb]
  rw [in_image,Equiv.symm_apply_apply]

theorem cut_fixed (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : Closed a B) :
    Arc.potential z (raw a B) = fun i => if i ∈ B then 0 else fixed a z i := by
  let f := fun i => if i ∈ B then 0 else fixed a z i
  have he : disc z (raw a B) *ᵥ f = drift (raw a B) := by
    funext i
    rw [disc,sub_mulVec,one_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      raw_mul,raw_drift,step]
    by_cases hi : i ∈ B <;> simp [f,hi,keep hb,walk hz]
  rw [Arc.potential,← he,mulVec_mulVec,nonsing_inv_mul _ (disc_inv hz (raw_sub _ _)),one_mulVec]

theorem link (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : Closed a B) (i : α) :
    Arc.potential z (raw a B) i - z*Arc.potential z (raw a B) (a.perm i) = step a B i := by
  simp only [cut_fixed hz hb,step,keep hb]
  split <;> simp [walk hz]

theorem cost (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : Closed a B) :
    gain z (raw a B) = (1-z^2)*∑ i, Arc.potential z (raw a B) i ^ 2 := by
  let f := Arc.potential z (raw a B)
  have he : ∑ i, f (a.perm i)^2 = ∑ i, f i^2 := Equiv.sum_comp a.perm fun i => f i^2
  rw [gain,raw_work,raw_pair,sub_mul,one_mul,← he]
  change 2*((∑ i,step a B i^2)/2 + z * ∑ i, step a B i * f (a.perm i)) = _
  conv_rhs => lhs;rw [he]
  rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← link hz hb i];unfold f;ring

theorem cost_split (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : Closed a B) :
    gain z (raw a B) = ∑ i, if i ∈ B then 0 else (1-z^2)*fixed a z i^2 := by
  rw [cost hz hb,cut_fixed hz hb,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ B <;> simp [hi]

end Dyson.Core.Exception
