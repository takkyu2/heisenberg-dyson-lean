module
public import Dyson.Core.Exposure.Transfer

/-! Basic rules for expectations of the random set of blocked sites. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure.Trial
open Finset Matrix Network HalfPlane
open scoped Classical

variable {α Ω ι : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
variable (a : Trial α Ω) {z : ℝ}

theorem statistic_const (hz : z ∈ Set.Icc (0:ℝ) 1) (c : ℝ) :
    a.statistic z (fun _ => c) = c := by
  apply (div_eq_iff (zero_lt_one.trans_le (a.normal_ge hz)).ne').mpr
  rw [normal,← count_scale]
  exact congrArg (a.countAt z) (funext fun _ => mul_comm _ _)

theorem statistic_nonneg (hz : z ∈ Set.Icc (0:ℝ) 1) {f : Finset α → ℝ}
    (hf : ∀ B, 0 ≤ f B) : 0 ≤ a.statistic z f :=
  (a.statistic_const hz 0).ge.trans (a.statistic_mono hz hf)

theorem statistic_add (z : ℝ) (f g : Finset α → ℝ) :
    a.statistic z (fun B => f B + g B) = a.statistic z f + a.statistic z g := by
  simp only [statistic,countAt,roll,mul_add,Finset.sum_add_distrib,add_div]

theorem statistic_sum (z : ℝ) (T : Finset ι) (f : ι → Finset α → ℝ) :
    a.statistic z (fun B => ∑ i ∈ T, f i B) = ∑ i ∈ T, a.statistic z (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [statistic,countAt,roll]
  | @insert i T hi ih =>
    simp only [sum_insert hi,statistic_add,ih]

def event (z : ℝ) (F : Finset α → Prop) :=
  a.statistic z fun B => if F B then 1 else 0

theorem event_mono (hz : z ∈ Set.Icc (0:ℝ) 1) {F G : Finset α → Prop} (h : ∀ B, F B → G B) :
    a.event z F ≤ a.event z G := by
  apply a.statistic_mono hz
  intro B; by_cases hf : F B
  · simp [hf,h B hf]
  · simp [hf]; split <;> norm_num

theorem event_union (hz : z ∈ Set.Icc (0:ℝ) 1) {F : Finset α → Prop}
    (T : Finset ι) (G : ι → Finset α → Prop)
    (h : ∀ B, F B → ∃ i ∈ T, G i B) :
    a.event z F ≤ ∑ i ∈ T, a.event z (G i) := by
  unfold event
  rw [← statistic_sum]
  apply a.statistic_mono hz
  intro B
  have hn (i : ι) (_ : i ∈ T) : (0:ℝ) ≤ if G i B then 1 else 0 := by split <;> norm_num
  by_cases hf : F B
  · obtain ⟨i,hi,hg⟩ := h B hf
    rw [ite_eq_left hf]
    exact (ite_eq_left hg).ge.trans (single_le_sum hn hi)
  · rw [ite_eq_right hf]; exact sum_nonneg hn

end Dyson.Core.Exposure.Trial
