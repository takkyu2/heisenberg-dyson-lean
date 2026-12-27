module
public import Dyson.Core.Exposure.Uniform

/-! Endpoint and continuity of the finite avoidance probabilities. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane Filter Topology
open scoped Classical

variable {α Ω : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
variable {z y ε : ℝ}

omit [Fintype α] in
theorem roll_zero (U : Finset α) (f : Finset α → ℝ) : roll 0 U f = f U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [roll,draw]
  | @insert i U hi ih => rw [roll_insert _ hi,ih]; ring

theorem extra_all (b : Board α) : covered (extra b univ) = ∅ := by
  rw [covered,extra_form]
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact blocked_out (mem_filter.mp hi).2 (mem_union_right _ (mem_union_right _ (mem_univ i)))

namespace Trial

variable (a : Trial α Ω)

theorem fully_zero {P : Finset α} (hp : P.Nonempty) : a.fully 0 P = 0 := by
  have he : ¬ P ⊆ ∅ := by simpa using hp.ne_empty
  simp only [fully_count,countAt,roll_zero,ask,extra_all,he,ite_false,mul_zero,sum_const_zero,
    zero_div]

theorem continuous_fully (P : Finset α) : ContinuousOn (fun z => a.fully z P) (Set.Icc 0 1) := by
  have hc (f : Board α → ℝ) : Continuous (fun z => a.countAt z f) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (roll_continuous _ _)
  simp only [fully_count,normal]
  exact (hc _).continuousOn.div (hc _).continuousOn fun z hz =>
    (zero_lt_one.trans_le (a.normal_ge hz)).ne'

theorem at_boundary (P : Finset α) {z c : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (h : ∀ y ∈ Set.Ico (0:ℝ) z, a.fully y P ≤ c) :
    a.fully z P ≤ c := by
  have hf : ∀ᶠ y in 𝓝[<] z, y ∈ Set.Ico (0:ℝ) z :=
    Ico_mem_nhdsLT hz
  have he := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Set.Icc (0:ℝ) 1)
    id (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio z) tendsto_id) (hf.mono fun _ hy => ⟨hy.1,hy.2.le.trans hz1⟩)
  exact le_of_tendsto ((a.continuous_fully P z ⟨hz.le,hz1⟩).tendsto.comp he)
    (hf.mono fun y hy => h y hy)

end Trial
end Dyson.Core.Exposure
