module
public import Dyson.Bloch.Ordered

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Filter Thermal Dilute

def sumPrice (a b c : ℝ) := |a| + |b| + |c|
def coldHeat := sumPrice (1/phaseVolume) ((3/16)/phaseVolume) 121
def coldSum := sumPrice bloch lattice (121*zeta 3)
def lowPrice := 4 * Cmag * ((2:ℝ)^(3/2:ℝ) * coldSum)

theorem sumPrice_pos (a b c : ℝ) : 0 ≤ sumPrice a b c := by unfold sumPrice; positivity
theorem coldHeat_pos : 0 < coldHeat := by unfold coldHeat sumPrice; positivity
theorem coldSum_pos : 0 ≤ coldSum := sumPrice_pos _ _ _
theorem lowPrice_pos : 0 ≤ lowPrice := by
  have := Cmag_pos; have := coldSum_pos; unfold lowPrice; positivity

theorem sum_combine {s a b c x : ℝ} (hs : 1 ≤ s)
    (he : |x - (a/s^(3/2:ℝ)+b/s^(5/2:ℝ))| ≤ c/s^3) :
    x ≤ sumPrice a b c / s^(3/2:ℝ) := by
  have ht : 0 < s := by linarith
  have ha := div_le_div_of_nonneg_right (le_abs_self a) (by positivity : 0 ≤ s^(3/2:ℝ))
  have hb : b/s^(5/2:ℝ) ≤ |b|/s^(3/2:ℝ) := by
    apply (div_le_div_of_nonneg_right (le_abs_self b) (by positivity : 0 ≤ s^(5/2:ℝ))).trans
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hs (by norm_num))
  have hc : c/s^3 ≤ |c|/s^(3/2:ℝ) := by
    apply (div_le_div_of_nonneg_right (le_abs_self c) (by positivity : 0 ≤ s^3)).trans
    rw [← Real.rpow_natCast]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hs (by norm_num))
  rw [sumPrice,add_div,add_div]
  linarith [(abs_le.mp he).2]

theorem heat_le {s : ℝ} (hs : 1 ≤ s) : heat s 0 ≤ coldHeat / s^(3/2:ℝ) := by
  apply sum_combine hs
  simpa only [← mul_div_assoc,mul_one] using heat_error hs

theorem returns_le {s : ℝ} (hs : 1 ≤ s) : returnSum s 1 ≤ coldSum / s^(3/2:ℝ) :=
  sum_combine hs (return_expansion hs).2

theorem half_le {s : ℝ} (hs : 2 ≤ s) :
    returnSum (s/2) 1 ≤ ((2:ℝ)^(3/2:ℝ) * coldSum)/s^(3/2:ℝ) := by
  apply (returns_le (show 1 ≤ s/2 by linarith)).trans_eq
  rw [Real.div_rpow (by linarith : 0 ≤ s) (by norm_num),div_div_eq_mul_div,mul_comm]

theorem lower : ∀ᶠ s : ℝ in atTop,
    returnSum s 1 - (1/2-m s) ≤ lowPrice / s^3 := by
  filter_upwards [spontaneous,eventually_ge_atTop (2:ℝ)] with s h hs
  have ht : 0 < s := by linarith
  have hd := sub_le_iff_le_add'.mpr (lower_density hs)
  apply hd.trans
  have := coldSum_pos
  apply (mul_le_mul_of_nonneg_left (half_le hs) (mul_nonneg (by norm_num) h.2.1)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2.2
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans_eq
  rw [← mul_div_assoc (4:ℝ) Cmag,div_mul_div_comm,← Real.rpow_add ht,lowPrice,
    show (3/2:ℝ)+3/2 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem lower_expansion : ∀ᶠ s : ℝ in atTop,
    bloch/s^(3/2:ℝ)+lattice/s^(5/2:ℝ) - (1/2-m s) ≤ (lowPrice + 121*zeta 3)/s^3 := by
  filter_upwards [lower,eventually_ge_atTop (1:ℝ)] with s h hs
  rw [add_div]
  linarith [(abs_le.mp (return_expansion hs).2).1]

end Dyson.Bloch
