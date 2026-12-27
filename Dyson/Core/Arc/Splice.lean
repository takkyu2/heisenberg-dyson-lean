module
public import Dyson.Core.Arc.Algebra

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]


theorem raw_row (a : Lift α) (B : Finset α) (i j : α) :
    kernel (raw a B) i j = if a.perm i = j then (if i ∈ B then 0 else 1) else 0 := by
  rw [raw_kernel,blind_left,route,Matrix.of_apply]
  split_ifs <;> rfl

theorem raw_mul (a : Lift α) (B : Finset α) (f : α → ℝ) (i : α) :
    (kernel (raw a B) *ᵥ f) i = if i ∈ B then 0 else f (a.perm i) := by
  simp [mulVec,dotProduct,raw_row,ite_mul]

theorem raw_in (a : Lift α) (B : Finset α) (f : α → ℝ) (i : α) :
    vecMul f (kernel (raw a B)) (a.perm i) = if i ∈ B then 0 else f i := by
  simp [vecMul,dotProduct,raw_row,mul_ite]

theorem raw_pair (a : Lift α) (B : Finset α) (f : α → ℝ) :
    rear (raw a B) ⬝ᵥ f = ∑ i, step a B i * f (a.perm i) := by
  rw [dotProduct,← Equiv.sum_comp a.perm]
  simp

theorem raw_splice (a b : Lift α) (B : Finset α) :
    raw (Dyson.Core.follow a b) B = splice (raw a B) (raw b (forward a B)) := by
  apply block_ext
  · rw [splice_kernel]
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_eq_single (a.perm i)]
    · rw [raw_row,raw_row,raw_row]
      simp only [mem_forward,Dyson.Core.follow,Equiv.trans_apply,ite_true]
      by_cases hi : i ∈ B <;> simp [hi]
    intro k hk
    rw [raw_row,ite_eq_right hk.symm,zero_mul]
  · rw [splice_drift,raw_drift,raw_drift,raw_drift]
    funext i
    rw [Pi.add_apply,raw_mul,step_follow,add_comm]
    split
    next h => simp [step,h]
    rfl
  · rw [splice_rear,raw_rear,raw_rear,raw_rear]
    funext j
    obtain ⟨i,rfl⟩ := (Dyson.Core.follow a b).perm.surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply,step_follow]
    change _ = vecMul _ _ (b.perm (a.perm i)) +
      step b (forward a B) (b.perm.symm (b.perm (a.perm i)))
    simp only [raw_in,mem_forward,Function.comp_apply,Equiv.symm_apply_apply]
    split
    next h => simp [step,h]
    rfl
  rw [splice_work,raw_pair,raw_work,raw_work,raw_work,raw_drift]
  conv_rhs => rhs; lhs; rw [← Equiv.sum_comp a.perm]
  simp only [Finset.sum_div,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [step_follow]; ring

theorem forward_move (a : Lift α) (B : Finset α) :
    forward a B = Exposure.image (move a.perm) B := rfl
theorem right_blind (a : Lift α) (B : Finset α) :
    kernel (raw a B) = route a.perm * blind (forward a B) := by
  ext i j
  rw [raw_row,blind_right,route,Matrix.of_apply]
  by_cases h : a.perm i = j
  · subst j; simp
  simp [h]

end Dyson.Core.Arc
