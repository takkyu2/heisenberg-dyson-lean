module
public import Dyson.Core.Exposure.Transfer

/-! Uniformity in arbitrary deterministic pin patterns follows by
checking the finite collection of terminal boards. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane Filter Topology
open scoped Classical

variable {α Ω : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
variable {z y ε : ℝ}

omit [Fintype α] in
theorem draw_continuous (U S : Finset α) : Continuous fun z => draw z U S := by
  apply continuous_finsetProd
  intro i _
  by_cases h : i ∈ S <;> simp only [h,ite_true,ite_false] <;> fun_prop

omit [Fintype α] in
theorem roll_continuous (U : Finset α) (f : Finset α → ℝ) :
    Continuous fun z => roll z U f :=
  continuous_finsetSum _ fun S _ => (draw_continuous U S).mul continuous_const

namespace Trial
variable (a : Trial α Ω)

def after (f : Board α → ℝ) (b : Board α) (z : ℝ) :=
  roll z univ (fun S => f (extra b S))

theorem after_uniform (f : Board α → ℝ) (z : ℝ) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ b, |after f b y - after f b z| < ε := by
  rw [eventually_all]
  intro b
  have h : Continuous fun y => after f b y := roll_continuous _ _
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h.tendsto z) ε he

theorem count_shift {f : Board α → ℝ} (h : ∀ b, after f b y ≤ after f b z + ε) :
    a.countAt y f ≤ a.countAt z f + ε := by
  calc
    _ ≤ ∑ r, a.wt r * (after f (a.wire r) z + ε) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h _) (a.pos _)
    _ = _ := by simp only [after,countAt,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,a.total,one_mul]

def ask (P : Finset α) (b : Board α) : ℝ :=
  colour b * if P ⊆ covered b then 1 else 0

theorem fully_count (z : ℝ) (P : Finset α) :
    a.fully z P = a.countAt z (ask P) / a.normal z := a.fully_eq _ _

theorem fully_mem (hz : z ∈ Set.Icc (0:ℝ) 1) (P : Finset α) :
    a.fully z P ∈ Set.Icc (0:ℝ) 1 := by
  have hp := zero_lt_one.trans_le (a.normal_ge hz)
  rw [fully_count]
  refine ⟨div_nonneg (a.count_nonneg hz ?_) hp.le,(div_le_one hp).mpr (a.count_mono hz ?_)⟩
  · intro b; exact mul_nonneg (factor_pos _ _).le (by split <;> norm_num)
  · intro b; exact mul_le_of_le_one_right (factor_pos _ _).le (by split <;> norm_num)

theorem shift (hz : z ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (P : Finset α) (he : 0 ≤ ε)
    (hc : ∀ b : Board α, |after colour b y - after colour b z| < ε)
    (ht : ∀ b, |after (ask P) b y - after (ask P) b z| < ε) :
    a.fully y P ≤ a.fully z P + 2*ε := by
  have hn : a.normal z ≤ a.normal y + ε := a.count_shift fun b =>
    by linarith [(abs_lt.mp (hc b)).1]
  have hm : a.countAt y (ask P) ≤ a.countAt z (ask P) + ε := a.count_shift fun b =>
    by linarith [(abs_lt.mp (ht b)).2]
  have hs := a.fully_mem hz P
  have hq := a.fully_count z P
  rw [eq_div_iff (zero_lt_one.trans_le (a.normal_ge hz)).ne'] at hq
  rw [fully_count,div_le_iff₀ (zero_lt_one.trans_le (a.normal_ge hy))]
  rw [← hq] at hm
  nlinarith [mul_le_mul_of_nonneg_left hn hs.1,mul_le_mul_of_nonneg_right hs.2 he,
    mul_le_mul_of_nonneg_left (a.normal_ge hy) he]

theorem uniform (α : Type) [Fintype α] [DecidableEq α]
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 z, y ∈ Set.Icc (0:ℝ) 1 →
      ∀ (Ω : Type) (_ : Fintype Ω) (a : Trial α Ω) (P : Finset α),
        a.fully y P ≤ a.fully z P + ε := by
  have hu : ∀ᶠ y in 𝓝 z, ∀ P : Finset α, ∀ b,
      |after (ask P) b y - after (ask P) b z| < ε/2 :=
    eventually_all.mpr fun P => after_uniform _ _ (half_pos he)
  filter_upwards [hu, after_uniform (colour (α := α)) z (half_pos he)] with y ht hc
  intro hy Ω _ a P
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_assoc',mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    a.shift hz hy P (half_pos he).le hc (ht P)

end Trial
end Dyson.Core.Exposure
