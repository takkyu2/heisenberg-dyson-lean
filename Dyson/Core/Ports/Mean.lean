module
public import Dyson.Core.Ports.Map

/-! The normalized two-color measure with arbitrary fixed pins. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Ports
open Finset Exposure HalfPlane
open scoped Classical

variable {α β Ω Ψ ι : Type} [DecidableEq α] [DecidableEq β]
  [Fintype α] [Fintype β] [Fintype Ω] [Fintype Ψ]
variable (a : Trial α Ω) (z : ℝ) (P : Finset α)

def count (f : Ω → Finset α → ℝ) :=
  ∑ r, a.wt r * roll z univ fun S =>
    let b := extra (extra (a.wire r) P) S
    Exposure.colour b * f r (covered b)

def assess (f : Ω → Finset α → ℝ) :=
  count a z P f / count a z P (fun _ _ => 1)

theorem count_eq (f : Ω → Finset α → ℝ) :
    count a z P f = a.weighted z P (fun r w => f r (captured w P)) := by
  simp only [count,Trial.weighted,roll,covered,captured,Exposure.colour,extra_form,Trial.follow_stop,
    empty_union,union_assoc]
  simp only [union_left_comm P]

theorem assess_eq (f : Ω → Finset α → ℝ) :
    assess a z P f = a.avg z P (fun r w => f r (captured w P)) := by
  rw [assess,Trial.avg,count_eq,count_eq]

theorem assess_statistic (f : Finset α → ℝ) :
    assess a z ∅ (fun _ => f) = a.statistic z f := by
  simp only [assess,count,Trial.statistic,Trial.countAt,Trial.normal,extra_form,union_empty,mul_one]

theorem assess_add (f g : Ω → Finset α → ℝ) :
    assess a z P (fun r B => f r B + g r B) = assess a z P f + assess a z P g := by
  simp only [assess,count,roll,mul_add,Finset.sum_add_distrib,add_div]

theorem assess_sum (T : Finset ι) (f : ι → Ω → Finset α → ℝ) :
    assess a z P (fun r B => ∑ i ∈ T, f i r B) = ∑ i ∈ T, assess a z P (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [assess,count,roll]
  | @insert i T hi ih => simp only [sum_insert hi,assess_add,ih]

theorem assess_scale (c : ℝ) (f : Ω → Finset α → ℝ) :
    assess a z P (fun r B => c * f r B) = c * assess a z P f := by
  rw [assess,assess,← mul_div_assoc]
  congr 1
  simp only [count,roll,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  refine sum_congr rfl fun _ _ => ?_
  ring

variable {z}

theorem count_one (hz : z ∈ Set.Icc (0:ℝ) 1) : 1 ≤ count a z P (fun _ _ => 1) := by
  refine a.total.ge.trans ?_
  unfold count
  refine sum_le_sum fun r _ => le_mul_of_one_le_right (a.pos r) ?_
  refine (roll_const z (univ : Finset α) 1).ge.trans ?_
  refine roll_mono hz fun _ => ?_
  simp only [mul_one]
  exact factor_ge _ _

theorem assess_const (hz : z ∈ Set.Icc (0:ℝ) 1) (c : ℝ) :
    assess a z P (fun _ _ => c) = c := by
  have he : assess a z P (fun _ _ => 1) = 1 :=
    div_self (zero_lt_one.trans_le (count_one a P hz)).ne'
  simpa only [mul_one,he] using assess_scale a z P c (fun _ _ => 1)

theorem assess_mono (hz : z ∈ Set.Icc (0:ℝ) 1) {f g : Ω → Finset α → ℝ}
    (h : ∀ r B, Candidate (a.wire r) P B → f r B ≤ g r B) :
    assess a z P f ≤ assess a z P g := by
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (count_one a P hz))
  unfold count
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (roll_mono hz fun S => ?_) (a.pos r)
  refine mul_le_mul_of_nonneg_left (h r _ ?_) (factor_pos _ _).le
  have hc := candidate_captured (extra (extra (a.wire r) P) S) ∅
  rw [candidate_iff,extra_form,extra_form,disjoint_union_right,disjoint_union_right] at hc
  rw [candidate_iff,covered,extra_form,extra_form]
  exact ⟨hc.2.2.1.2,hc.2.1,hc.2.2.1.1⟩

theorem assess_nonneg (hz : z ∈ Set.Icc (0:ℝ) 1) {f : Ω → Finset α → ℝ}
    (h : ∀ r B, 0 ≤ f r B) : 0 ≤ assess a z P f :=
  (assess_const a P hz 0).ge.trans (assess_mono a P hz fun r B _ => h r B)

end Dyson.Core.Ports
