module
public import Dyson.Bloch.Powers

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Pass Dilute Filter Topology

variable {i j k r : ℕ} {s t u h z : ℝ}

open Real

def lastCoeff := coldHeat + scarCoeff + damageCoeff

theorem lastCoeff_pos : 0 < lastCoeff := add_pos (add_pos coldHeat_pos scarCoeff_pos) damageCoeff_pos

theorem size_mono {a b : ℕ} {C : ℝ} (hc : 0 ≤ C) (h : a ≤ b) (i : ℕ) :
    C / unitSize i ^ b ≤ C / unitSize i ^ a :=
  div_le_div_of_nonneg_left hc (pow_pos (size_pos _) _) (pow_le_pow_right₀ (size_ge i) h)

theorem last_rate (i : ℕ) : unitSize i ^ 60 ≤ rate3 (2*cutoff i) := by
  have ht : (cutoff i:ℝ) ≤ (↑(2*cutoff i:ℕ):ℝ) := by push_cast; linarith
  rw [stop_size] at ht
  have := size_pos i
  exact (rpow_half i 20).symm.le.trans (rpow_le_rpow (by positivity) ht (by norm_num))

theorem last_heat (hs : Bracket s i)
    (he : exp (-(chargeRate*dyad i/2)) ≤ 1/unitSize i ^ 86) :
    heatInf i ((↑(2*cutoff i:ℕ):ℝ)*s) (dyad i) ≤ lastCoeff / unitSize i ^ 84 := by
  have hj := Nat.mul_pos (by decide : 0 < 2) (cutoff_pos i)
  have hp := size_pos i
  have hv := (free_small hs hj).trans (div_le_div_of_nonneg_left coldHeat_pos.le
    (show 0 < unitSize i ^ 60 * unitSize i ^ 24 by positivity)
    (mul_le_mul_of_nonneg_right (last_rate i) (by positivity)))
  have hh := (scar_small hs hj).trans (div_le_div_of_nonneg_left scarCoeff_pos.le
    (show 0 < unitSize i ^ 60 * unitSize i ^ 43 by positivity)
    (mul_le_mul_of_nonneg_right (last_rate i) (by positivity)))
  rw [← pow_add] at hv hh
  have hl := (damage_small hs (Nat.le_succ _) he).trans
    (size_mono damageCoeff_pos.le (by decide : 84 ≤ 86) i)
  have hw := hh.trans (size_mono scarCoeff_pos.le (by decide : 84 ≤ 60+43) i)
  change _ ≤ coldHeat / unitSize i ^ 84 at hv
  rw [heatInf,lastCoeff,add_div,add_div]
  linarith only [hv,hl,hw]

def endCoeff := 4*traceCoeff + localTax*lastCoeff + cloudCoeff

theorem endCoeff_pos : 0 < endCoeff :=
  add_pos (add_pos (mul_pos (by norm_num) traceCoeff_pos)
    (mul_pos localTax_pos lastCoeff_pos)) cloudCoeff_pos

theorem end_small (hs : Bracket s i)
    (he : exp (-(chargeRate*dyad i/2)) ≤ 1/unitSize i ^ 86) :
    endInf i (spanAt i) (cutoff i) s (dyad i) ≤ endCoeff / unitSize i ^ 43 := by
  have hp := size_pos i
  have hq := hs.pos
  have hh := (size_time hs).1
  have hv := traceCoeff_pos
  have hl := localTax_pos
  have hb := lastCoeff_pos
  have hm : hazard i (spanAt i) ≤ cloudCoeff / unitSize i ^ 44 := by
    rw [hazard_size,span_size]
    apply le_trans _ (size_mono cloudCoeff_pos.le (by decide : 44 ≤ 58) i)
    exact le_of_eq (by field_simp)
  have hu : localTax*(↑(spanAt i):ℝ)^2/s *
        heatInf i ((↑(2*cutoff i:ℕ):ℝ)*s) (dyad i) ≤
        localTax*lastCoeff / unitSize i ^ 44 := by
    rw [span_size]
    apply (mul_le_mul_of_nonneg_left (last_heat hs he) (by positivity :
      0 ≤ localTax*(unitSize i ^ 28)^2/s)).trans
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hh) (by positivity)).trans_eq
        (by field_simp)
  have ht : 4*traceCoeff/(s*spanAt i) ≤ 4*traceCoeff / unitSize i ^ 44 := by
    rw [span_size]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (show unitSize i ^ 44 = unitSize i ^ 16 * unitSize i ^ 28 by rw [← pow_add]).le.trans
      (mul_le_mul_of_nonneg_right hh (by positivity))
  apply (add_le_add (add_le_add ht hu) hm).trans
  rw [← add_div,← add_div]
  exact size_mono endCoeff_pos.le (by decide) i

end Dyson.Bloch
