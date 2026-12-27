module
public import Dyson.Scattering.Rows
public import Dyson.Scattering.CertU
public import Dyson.Scattering.CertV

/-! Outward rounding of the two integrals and the scattering constant. -/

@[expose] public section
noncomputable section
open Finset

namespace Dyson.Cubic

set_option exponentiation.threshold 1024

set_option maxHeartbeats 1500000 in
theorem I_interval : 0.51638605915197801815601 ≤ I ∧ I ≤ 0.51638605915197801815620 := by
  obtain ⟨hu,hb,hs,_⟩ := row_256
  have h := CertU.certified
  dsimp only at h
  rw [hs, flux, hu, hb] at h
  rw [I_sum]
  refine ⟨le_trans ?_ h.1, le_trans h.2 ?_⟩ <;>
    norm_num [tolerance, weight, rise, CertU.K, CertU.P, back]

set_option maxHeartbeats 1500000 in
theorem v_interval : 0.20984169531629725596217 ≤ ∑' n, v n ∧
    ∑' n, v n ≤ 0.20984169531629725596236 := by
  obtain ⟨hu,hb,_,hs⟩ := row_256
  have h := CertV.certified
  dsimp only at h
  rw [hs, flux, hu, hb] at h
  refine ⟨le_trans ?_ h.1, le_trans h.2 ?_⟩ <;>
    norm_num [tolerance, weight, rise, CertV.K, CertV.P, back]

theorem x_interval : 0.18523745702555411605646 ≤ x ∧ x ≤ 0.18523745702555411605675 := by
  rw [x_sum]
  constructor <;> linarith only [v_interval.1, v_interval.2]

theorem x_unit : 0 < x ∧ x < 1 := by
  constructor <;> linarith only [x_interval.1, x_interval.2]

theorem Q_interval : 1.64739265821251824292 ≤ Q ∧ Q ≤ 1.64739265821251824293 := by
  unfold Q
  have h : 0 < 3*(1-x) := by linarith only [x_unit.2]
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ h]
    have h' := mul_le_mul_of_nonneg_right I_interval.1 h.le
    linarith only [h', x_interval.1]
  · rw [← le_sub_iff_add_le', div_le_iff₀ h]
    have h' := mul_le_mul_of_nonneg_right I_interval.2 h.le
    linarith only [h', x_interval.2]

end Dyson.Cubic
