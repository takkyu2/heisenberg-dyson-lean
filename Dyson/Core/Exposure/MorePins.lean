module
public import Dyson.Core.Exposure.Sparse

/-! Coupling by adding an independent second layer. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane
open scoped Classical

variable {α : Type} [DecidableEq α] {z w : ℝ} {U : Finset α}

def roll (z : ℝ) (U : Finset α) (f : Finset α → ℝ) :=
  ∑ S ∈ U.powerset, draw z U S * f S

theorem roll_insert (z : ℝ) {i : α} (hi : i ∉ U) (f : Finset α → ℝ) :
    roll z (insert i U) f = roll z U (fun S => z * f S + (1-z)*f (insert i S)) := by
  rw [roll,roll,sum_powerset_insert hi,← Finset.sum_add_distrib]
  refine sum_congr rfl fun S hs => ?_
  rw [draw_take z hi,draw_skip z hi (mem_powerset.mp hs)]
  ring

theorem roll_mono (hz : z ∈ Set.Icc (0:ℝ) 1) {f g : Finset α → ℝ}
    (h : ∀ S, f S ≤ g S) : roll z U f ≤ roll z U g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (draw_nonneg hz _ _)

theorem roll_const (z : ℝ) (U : Finset α) (c : ℝ) : roll z U (fun _ => c) = c := by
  rw [roll,← Finset.sum_mul,draw_total,one_mul]

theorem roll_add (z : ℝ) (U : Finset α) (f g : Finset α → ℝ) :
    roll z U (fun S => f S + g S) = roll z U f + roll z U g := by
  simp only [roll,mul_add,Finset.sum_add_distrib]

theorem roll_scale (z : ℝ) (U : Finset α) (c : ℝ) (f : Finset α → ℝ) :
    roll z U (fun S => c * f S) = c * roll z U f := by
  rw [roll,roll,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem roll_union (z w : ℝ) (U : Finset α) (f : Finset α → ℝ) :
    roll (z*w) U f = roll z U (fun S => roll w U (fun T => f (S ∪ T))) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [roll,draw]
  | @insert i U hi ih =>
    rw [roll_insert _ hi,roll_insert _ hi,ih]
    refine congrArg (roll z U) (funext fun S => ?_)
    rw [roll_insert _ hi,roll_insert _ hi,← roll_scale,← roll_scale,← roll_add]
    refine congrArg (roll w U) (funext fun T => ?_)
    simp only [insert_union,union_insert,insert_idem]
    ring

variable [Fintype α]

theorem roll_disjoint (w : ℝ) (B : Finset α) (c : ℝ) :
    roll w univ (fun T => if Disjoint T B then c else 0) = w^B.card * c := by
  have h := draw_avoid w univ B
  rw [univ_inter] at h
  rw [← h,Finset.sum_mul,roll]
  exact sum_congr rfl fun _ _ => by split <;> simp

def colour (a : Board α) := factor a.2 a.1
def covered (a : Board α) := captured a ∅
def extra (a : Board α) (T : Finset α) := follow a (stop T)

omit [Fintype α] in
theorem extra_form (a : Board α) (T : Finset α) : extra a T = (a.1 ∪ T,a.2) :=
  Trial.follow_stop _ _

omit [Fintype α] in
theorem extra_extra (a : Board α) (S T : Finset α) :
    extra (extra a S) T = extra a (S ∪ T) := by simp only [extra_form,union_assoc]

theorem extra_le (a : Board α) (T : Finset α) : colour (extra a T) ≤ colour a := by
  rw [colour,extra_form]; exact factor_anti _ _ _

theorem extra_subset (a : Board α) (T : Finset α) : covered (extra a T) ⊆ covered a := by
  simp only [covered,captured,empty_union,extra_form]
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,blocked_iff.mpr fun i hi =>
    blocked_iff.mp (mem_filter.mp hj).2 i (mem_union_left _ hi)⟩

theorem unchanged (a : Board α) {T : Finset α} (h : Disjoint T (covered a)) :
    covered (extra a T) = covered a ∧ colour (extra a T) = colour a := by
  have he : Seen (covered a) a (extra a T) := by
    intro i hi
    have hn := disjoint_right.mp h ((candidate_captured a ∅).stays i hi)
    simp [extra_form,clear,hn]
  have hc : Candidate (extra a T) ∅ (covered a) :=
    he.candidate.mp (candidate_captured _ _)
  have hb := Subset.antisymm (extra_subset a T) hc.sub
  refine ⟨hb,?_⟩
  have ht := he.frozen
  unfold covered at ht hb
  rw [← hb,frozen_factor,empty_union,hb,frozen_factor,empty_union] at ht
  exact ht.symm

end Dyson.Core.Exposure
