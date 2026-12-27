module
public import Dyson.Core.Exposure.Bootstrap

/-! Sparsity for larger sets, restricted only by the observed total
mass. The factor exp(2 c m) is per test point. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Real

variable {α : Type} [Fintype α] [DecidableEq α] {a z c : ℝ} {Q : Set (Query α)}

theorem log_lower {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    -(2*u) ≤ log (1-u) := by
  have hp : 0 < 1-u := by linarith [hu.2]
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at ht
  have he : (1-u)⁻¹ ≤ 1+2*u := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  linarith

theorem price {k m : ℕ} {w : ℝ} (h : c*k ∈ Set.Icc (0:ℝ) (1/2)) (hw : 1-c*k ≤ w) :
    1 ≤ w^m * exp (2*c*m)^k := by
  have hp : 0 < 1-c*k := by linarith [h.2]
  have he : exp (-(2*(c*k))) ≤ w := by
    rw [← log_le_log_iff (exp_pos _) (hp.trans_le hw),log_exp]
    exact (log_lower h).trans (log_le_log hp hw)
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le he m)
    (pow_nonneg (exp_pos _).le k))
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  exact one_le_exp_iff.mpr (by linarith)

theorem small_le_full (q : Query α) (hz : z ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    q.circuit.small z q.P m ≤ q.circuit.fully z q.P := by
  rw [Trial.small,Trial.fully_eq]
  apply q.circuit.statistic_mono hz
  intro S; split_ifs <;> norm_num
  grind

theorem large_test (ha : 0 ≤ a) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ y ∈ Set.Icc (0:ℝ) z, ValidAt Q c a y)
    {q : Query α} (hq : q ∈ Q) (hc : c*q.P.card ∈ Set.Icc (0:ℝ) (1/2)) (m : ℕ) :
    q.circuit.small z q.P m ≤ (exp (2*c*m)*a)^q.P.card := by
  by_cases he : c*q.P.card ≤ 1-z
  · exact (small_le_full q hz m).trans ((h z ⟨hz.1,le_rfl⟩ q hq he).trans
      (pow_le_pow_left₀ ha (le_mul_of_one_le_left ha (one_le_exp_iff.mpr
        (by have ht := hc.1; have hi : 0 < (q.P.card:ℝ) := by exact_mod_cast card_pos.mpr q.nonempty
            have hp := nonneg_of_mul_nonneg_left ht hi
            positivity))) _))
  let y := 1-c*q.P.card
  have hy : 0 < y := by unfold y; linarith [hc.2]
  have hyz : y < z := by unfold y; linarith
  have hp := hy.trans hyz
  let w := y/z
  have hw : w ∈ Set.Icc (0:ℝ) 1 := ⟨(div_pos hy hp).le,(div_le_one hp).mpr hyz.le⟩
  have ht : z*w = y := mul_div_cancel₀ _ hp.ne'
  have hl : y ≤ w := le_div_self hy.le hp hz.2
  have hg := q.circuit.small_bound hz hw q.P m
  rw [ht] at hg
  have hb := hg.trans (h y ⟨hy.le,hyz.le⟩ q hq (by unfold y; linarith))
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos hy hp) m)
  rw [← mul_assoc]
  exact hb.trans (le_mul_of_one_le_left (pow_nonneg ha _) (price hc hl))

end Dyson.Core.Exposure
