module
public import Dyson.Bloch.Magnet

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Pass Dilute Filter Topology

variable {i j k r : ℕ} {s t u h z : ℝ}

open Thermal Real

def part (s h : ℝ) (N : ℕ) :=
  ∑ j ∈ range N, exp (-((j:ℝ)+1)*h)*Thermal.heat (((j:ℝ)+1)*s) 0

theorem part_limit (hs : 1 ≤ s) (hh : 0 ≤ h) :
    Tendsto (part s h) atTop (𝓝 (returnSum s (exp (-h)))) := by
  have hz : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  refine (free_summable hs hz).hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun N => ?_)
  exact sum_congr rfl fun j _ => by rw [← Real.exp_nat_mul]; push_cast; ring_nf

theorem short_pos {L : ℕ} [NeZero L] (s h : ℝ) (k : ℕ) :
    0 ≤ short L s h k :=
  sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (torHeat_pos _ _)

theorem lift_bound (hs : 0 ≤ s) (hh : 0 < h) (k : ℕ) (n : ℕ) :
    short (side n) s h k -
      4 * (1/2-phiL (side n) s h/h) * short (side n) (s/2) 0 k ≤ depression (side n) s h := by
  rw [sub_le_iff_le_add]
  apply (lower_short (by have := side_ge n; omega) hs hh.le k).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (mL_secants hs hh).1)
      (by norm_num)) (short_pos _ _ _)) _

theorem lower_fixed (hs : 2 ≤ s) (hh : 0 < h)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, returnSum s (exp (-h)) -
      4*(1/2-phi s h/h)*returnSum (s/2) 1 - ε ≤ depression (side n) s h := by
  have ht : 0 ≤ s := by linarith
  have hu : 0 ≤ s/2 := by linarith
  have hp := (part_limit (by linarith : 1 ≤ s) hh.le).sub
    ((partial_limit (by linarith : 1 ≤ s/2)).const_mul (4*(1/2-phi s h/h)))
  obtain ⟨k,hk⟩ := (hp.eventually (eventually_gt_nhds (sub_lt_self _ he))).exists
  have hv := (short_volume ht h k).sub
    ((((phi_limit s h).div_const h).const_sub (1/2) |>.const_mul 4).mul
      (short_volume hu 0 k))
  simp only [mul_zero,Real.exp_zero,one_mul] at hv
  filter_upwards [hv.eventually (eventually_gt_nhds hk)] with n hn
  exact (le_of_lt hn).trans (lift_bound ht hh k n)

theorem D1_fixed : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, |depression (side n) s h - returnSum s (exp (-h))| ≤
      price1/s^(66/25:ℝ) + ε := by
  filter_upwards [upper_fixed,spontaneous,eventually_ge_atTop (2:ℝ)] with s hu hm hs h hh ε he
  have ht : 1 ≤ s := by linarith
  have hl : 0 ≤ s := by linarith
  have hv := zero_lt_one.trans_le ht
  have hd : 0 ≤ returnSum (s/2) 1 := ge_of_tendsto'
    (partial_limit (by linarith : 1 ≤ s/2)) fun _ =>
      sum_nonneg fun _ _ => free_positive (by positivity)
  have h1 : 4*(1/2-phi s h/h)*returnSum (s/2) 1 ≤ lowPrice/s^3 := by
    have hc := coldSum_pos
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sub_le_sub le_rfl (m_le_secant hl hh)).trans hm.2.2) (by norm_num : (0:ℝ) ≤ 4)) hd).trans
    have := Cmag_pos
    apply (mul_le_mul_of_nonneg_left (half_le hs) (by positivity)).trans_eq
    rw [← mul_div_assoc (4:ℝ) Cmag,div_mul_div_comm,← Real.rpow_add hv,lowPrice,
      show (3/2:ℝ)+3/2 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have h2 := h1.trans (slower3 lowPrice_pos ht (by norm_num : (66:ℝ)/25 ≤ 3))
  have h3 := slower upperPrice_pos.le ht (by norm_num : (66:ℝ)/25 ≤ 43/16)
  have h4 := div_nonneg upperPrice_pos.le (show 0 ≤ s^(66/25:ℝ) by positivity)
  have h5 := div_nonneg lowPrice_pos (show 0 ≤ s^(66/25:ℝ) by positivity)
  filter_upwards [hu h hh ε he,lower_fixed hs hh he] with n hn hn'
  rw [price1,add_div,abs_le]; constructor <;> linarith only [h2,h3,h4,h5,hn,hn']

end Dyson.Bloch
