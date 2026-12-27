module
public import Dyson.Bloch.Begin
public import Dyson.Bloch.Last

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Pass Dilute Filter Topology

variable {i j k r : ℕ} {s t u h z : ℝ}

open Real Thermal

def pinCoeff := 2*densityCoeff^2 + (320*Pass.fee+40)*(1 + cloudCoeff*(2^100)^3)

theorem pinCoeff_pos : 0 < pinCoeff := by
  have := Pass.fee_pos; have := densityCoeff_pos; have := cloudCoeff_pos
  unfold pinCoeff; positivity

theorem pin_small (i : ℕ) : overhead i 0 ≤ pinCoeff / unitSize i ^ 43 := by
  have hp := size_pos i
  have ht := Pass.fee_pos
  have hc := cloudCoeff_pos
  have ha : hazard i (radiusAt i) ≤ cloudCoeff*(2^100)^3 / unitSize i ^ 48 := by
    apply le_trans _ (size_mono (by positivity) (by decide : 48 ≤ 94) i)
    rw [hazard_size,radius_eq,square_size]
    exact le_of_eq (by field_simp)
  apply le_trans _ (size_mono pinCoeff_pos.le (by decide : 43 ≤ 48) i)
  rw [overhead,mul_zero,add_zero,common_size,square_size]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add_right ha _) (by positivity))).trans_eq ?_
  rw [pinCoeff]
  field_simp

def warmCoeff := headCoeff + 2*endCoeff + pinCoeff/2
def upperPrice := warmCoeff * (2^88:ℝ)^(43/16:ℝ)
theorem warmCoeff_pos : 0 < warmCoeff :=
  add_pos (add_pos headCoeff_pos (mul_pos two_pos endCoeff_pos)) (div_pos pinCoeff_pos two_pos)
theorem upperPrice_pos : 0 < upperPrice := mul_pos warmCoeff_pos (by positivity)

theorem warm_to_price (hs : Bracket s i) :
    warmCoeff/unitSize i ^ 43 ≤ upperPrice/s^(43/16:ℝ) := by
  have ht := hs.pos
  have hp := size_pos i
  have hh := rpow_le_rpow ht.le (size_time hs).2 (show (0:ℝ) ≤ 43/16 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity),← rpow_natCast_mul hp.le,
    show (↑(16:ℕ):ℝ)*(43/16) = ((43:ℕ):ℝ) by norm_num,rpow_natCast] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity),upperPrice,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh warmCoeff_pos.le

theorem price_bound (hs : Bracket s i) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (he : exp (-(chargeRate*dyad i/2)) ≤ 1/unitSize i ^ 86) :
    upperCap i s z ≤ returnSum s z + upperPrice/s^(43/16:ℝ) := by
  apply le_trans _ (add_le_add_right (warm_to_price hs) _)
  rw [upperCap,dayInf,warmCoeff,add_div,add_div]
  have ht := head_small hs hz he
  have hu := end_small hs he
  have hv := pin_small i
  simp only [div_eq_mul_inv] at ht hu hv ⊢
  linarith only [ht,hu,hv]

theorem upper : ∀ᶠ s : ℝ in atTop,
    1/2 - m s - returnSum s 1 ≤ upperPrice/s^(43/16:ℝ) := by
  filter_upwards [bracket_eventually (clear_eventually.and exp_small)] with s hs
  obtain ⟨i,hi,hc,he⟩ := hs
  exact sub_le_iff_le_add'.mpr ((upper_world hi hc).trans (price_bound hi ⟨zero_le_one,le_rfl⟩ he))

theorem upper_fixed : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, depression (side n) s h ≤
      returnSum s (exp (-h)) + upperPrice/s^(43/16:ℝ) + ε := by
  filter_upwards [bracket_eventually (clear_eventually.and exp_small)] with s hs h hh ε he
  obtain ⟨i,hi,hc,hf⟩ := hs
  have hz : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  filter_upwards [upper_field hi hc hh he] with n hn
  exact hn.trans (add_le_add_left (price_bound hi hz hf) _)

end Dyson.Bloch
