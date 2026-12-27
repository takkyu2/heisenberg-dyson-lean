module
public import Dyson.Core.Exposure.MorePins

/-! Comparison for a cutoff on the total number of blocked sites.
No independence under the colour-weighted measure is assumed. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure.Trial
open Finset Matrix Network HalfPlane
open scoped Classical

variable {α Ω : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
variable (a : Trial α Ω) {z w : ℝ}

def countAt (a : Trial α Ω) (z : ℝ) (f : Board α → ℝ) :=
  ∑ r, a.wt r * roll z univ (fun S => f (extra (a.wire r) S))

def normal (a : Trial α Ω) (z : ℝ) := a.countAt z colour

def statistic (a : Trial α Ω) (z : ℝ) (f : Finset α → ℝ) :=
  a.countAt z (fun b => colour b * f (covered b)) / a.normal z

theorem fully_eq (z : ℝ) (P : Finset α) :
    a.fully z P = a.statistic z fun S => if P ⊆ S then 1 else 0 := by
  simp only [fully,avg,weighted,statistic,countAt,normal,roll,covered,
    mul_one,colour,extra_form,follow_stop,empty_union]

theorem count_mono (hz : z ∈ Set.Icc (0:ℝ) 1) {f g : Board α → ℝ}
    (h : ∀ b, f b ≤ g b) : a.countAt z f ≤ a.countAt z g :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (roll_mono hz fun _ => h _) (a.pos r)

theorem count_one (z : ℝ) : a.countAt z (fun _ => 1) = 1 := by
  simp only [countAt,roll_const,mul_one,a.total]

theorem count_scale (z c : ℝ) (f : Board α → ℝ) :
    a.countAt z (fun b => c * f b) = c * a.countAt z f := by
  simp only [countAt,roll_scale,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem normal_ge (hz : z ∈ Set.Icc (0:ℝ) 1) : 1 ≤ a.normal z :=
  (a.count_one z).ge.trans (a.count_mono hz fun _ => factor_ge _ _)

theorem count_nonneg (hz : z ∈ Set.Icc (0:ℝ) 1) {f : Board α → ℝ} (h : ∀ b, 0 ≤ f b) :
    0 ≤ a.countAt z f := by
  have he := a.count_mono hz (f := fun _ => 0) h
  simpa only [countAt,roll_const,mul_zero,sum_const_zero] using he

theorem count_mul (z w : ℝ) (f : Board α → ℝ) :
    a.countAt (z*w) f = a.countAt z (fun b => roll w univ (fun T => f (extra b T))) := by
  simp only [countAt,roll_union z w,extra_extra]

theorem normal_mul (hz : z ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    a.normal (z*w) ≤ a.normal z := by
  rw [normal,normal,count_mul]
  apply a.count_mono hz
  intro b
  exact (roll_mono hw fun T => extra_le b T).trans_eq (roll_const _ _ _)

theorem statistic_mono (hz : z ∈ Set.Icc (0:ℝ) 1) {f g : Finset α → ℝ} (h : ∀ S, f S ≤ g S) :
    a.statistic z f ≤ a.statistic z g :=
  div_le_div_of_nonneg_right (a.count_mono hz fun _ =>
    mul_le_mul_of_nonneg_left (h _) (factor_pos _ _).le)
    (zero_le_one.trans (a.normal_ge hz))

theorem transfer (hz : z ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
    {f : Finset α → ℝ} (hf : ∀ S, 0 ≤ f S) :
    a.statistic z (fun S => w^S.card * f S) ≤ a.statistic (z*w) f := by
  have hm : z*w ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hz.1 hw.1, (mul_le_of_le_one_right hz.1 hw.2).trans hz.2⟩
  have hp := zero_lt_one.trans_le (a.normal_ge hm)
  unfold statistic
  apply le_trans _ (div_le_div_of_nonneg_left
    (a.count_nonneg hm (f := fun b => colour b * f (covered b)) fun _ => mul_nonneg (factor_pos _ _).le (hf _)) hp
    (a.normal_mul hz hw))
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (a.normal_ge hz))
  rw [count_mul]
  apply a.count_mono hz
  intro b
  rw [mul_left_comm,← roll_disjoint]
  refine roll_mono hw fun T => ?_
  by_cases ht : Disjoint T (covered b)
  · rw [ite_eq_left ht,(unchanged b ht).1,(unchanged b ht).2]
  · rw [ite_eq_right ht]
    exact mul_nonneg (factor_pos _ _).le (hf _)

theorem statistic_scale (z c : ℝ) (f : Finset α → ℝ) :
    c * a.statistic z f = a.statistic z (fun S => c * f S) := by
  unfold statistic
  rw [← mul_div_assoc,← count_scale]
  refine congrArg (· / a.normal z) (congrArg (a.countAt z) (funext fun b => ?_))
  exact mul_left_comm _ _ _

def small (z : ℝ) (P : Finset α) (m : ℕ) :=
  a.statistic z fun B => if P ⊆ B ∧ B.card ≤ m then 1 else 0

theorem small_bound (hz : z ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (P : Finset α) (m : ℕ) :
    w^m * a.small z P m ≤ a.fully (z*w) P := by
  rw [fully_eq,small,statistic_scale]
  refine le_trans ?_ (a.transfer hz hw (f := fun S => if P ⊆ S then 1 else 0)
    (fun S => by split <;> norm_num))
  apply a.statistic_mono hz
  intro B
  by_cases h : P ⊆ B ∧ B.card ≤ m
  · rw [ite_eq_left h,ite_eq_left h.1,mul_one,mul_one]
    exact pow_le_pow_of_le_one hw.1 hw.2 h.2
  · rw [ite_eq_right h,mul_zero]
    exact mul_nonneg (pow_nonneg hw.1 _) (by split <;> norm_num)

end Dyson.Core.Exposure.Trial
