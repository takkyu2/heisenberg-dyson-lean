module
public import Dyson.Core.Revelation.Duet

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Diamagnetic
theorem down_fixed (a : Lift α) (σ : Spin α) :
    Closed a (down σ) ↔ σ = paint a σ := by
  rw [Closed,Finset.ext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  rw [in_image]
  simp only [down,mem_filter,true_and,mem_univ,paint]
  cases σ i <;> cases σ (a.perm.symm i) <;> simp

theorem current_down (a : Lift α) (σ : Spin α) (ha : ∑ i, a.disp i = 0) :
    current a σ = -2*shift a (down σ) := by
  have ht : (∑ i, d a i) = 0 := by unfold d; exact_mod_cast ha
  rw [current,← add_zero (-2*_),← ht,shift,down,sum_filter,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases σ i <;> simp [charge,d] <;> ring

theorem colored_duet (a : Lift α) (h u : ℝ) (ha : ∑ i, a.disp i = 0) (f : ℝ → ℝ) :
    colored a h f = offset α h *
      duet a (Real.exp (-h)) u (fun _ D => f (-2*shift a D)) := by
  rw [colored,marginal,domain,sum_filter,← Equiv.sum_comp (spinSets α),Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  change _ = _ * if Closed a (down σ) then Real.exp (-h) ^ (down σ).card * f (-2*shift a (down σ)) else 0
  rw [longitudinal,Matrix.diagonal_apply,current_down _ _ ha]
  simp only [down_fixed]
  split
  · rw [← mul_assoc,offset,← Real.exp_nat_mul,← Real.exp_add,mag_down]
    congr 2; ring
  simp

theorem zero_join {a : Lift α} {b : Lift α} (ha : ∑ i, a.disp i = 0) (hb : ∑ i, b.disp i = 0) :
    (∑ i, (Dyson.Core.follow a b).disp i) = 0 := by rw [total_follow,ha,hb,zero_add]

open Sweeps Dilute

theorem tour_total (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    ∀ r, ∑ i, ((tour hL hp l).path r).disp i = 0 := by
  induction l with
  | nil => intro r; simp [tour,Arc.start,idle]
  | cons e l ih =>
    rintro ⟨r,v⟩
    have he : ∑ i, (fire e r).disp i = 0 := by
      cases r; simp [fire,idle]; exact bond_total e
    exact zero_join he (ih v)

theorem schedule_total (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ∀ r, ∑ i, ((schedule hL hp n).path r).disp i = 0 := by
  induction n with
  | zero => intro r; simp [schedule,Arc.start,idle]
  | succ n ih =>
    rintro ⟨r,v⟩
    exact zero_join (ih r) (tour_total hL hp _ v)

end Dyson.Core.Revelation
