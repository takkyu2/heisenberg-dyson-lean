module
public import Dyson.Bloch.World

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Pass Dilute Filter Topology

variable {i j k r : ℕ} {s t u h z : ℝ}

open Dyson.Core.Geometry Real

def unitSize (i : ℕ) := √(dyad i)

theorem size_ge (i : ℕ) : 1 ≤ unitSize i := by simpa only [unitSize, Real.sqrt_one] using Real.sqrt_le_sqrt (dyad_ge i)
theorem size_pos (i : ℕ) : 0 < unitSize i := zero_lt_one.trans_le (size_ge i)
theorem square_size (i : ℕ) : dyad i = unitSize i ^ 2 := (sq_sqrt (dyad_pos i).le).symm
theorem span_size (i : ℕ) : (spanAt i:ℝ) = unitSize i ^ 28 := by
  rw [span_eq,square_size,← pow_mul]
theorem stop_size (i : ℕ) : (cutoff i:ℝ) = unitSize i ^ 40 := by
  rw [cutoff_eq,square_size,← pow_mul]
theorem common_size (i : ℕ) : common i = densityCoeff / unitSize i ^ 24 := by
  rw [common,fineRate,square_size,← pow_mul,mul_one_div]
theorem hazard_size (i r : ℕ) :
    hazard i r = cloudCoeff * (r:ℝ)^3 / unitSize i ^ 142 := by
  rw [hazard,square_size,← pow_mul]

theorem size_time (hs : Bracket s i) :
    unitSize i ^ 16 ≤ s ∧ s ≤ 2^88 * unitSize i ^ 16 := by
  have he : dyad i ^ 8 = unitSize i ^ 16 := by rw [square_size,← pow_mul]
  rw [← he]; exact ⟨time_floor hs,hs.2⟩

theorem size_time_div (hs : Bracket s i) :
    unitSize i ^ 14 ≤ s/dyad i/2 := by
  have hh := dyad_pos i
  rw [div_div,le_div_iff₀ (by positivity)]
  apply le_trans _ hs.1
  rw [square_size]
  nlinarith only [show 0 ≤ unitSize i ^ 16 by positivity]

theorem rpow_half (i a : ℕ) :
    (unitSize i ^ (2*a))^(3/2:ℝ) = unitSize i ^ (3*a) := by
  rw [← Real.rpow_natCast_mul (size_pos _).le,← Real.rpow_natCast]
  congr 1; push_cast; ring

def rate3 (j : ℕ) := (j:ℝ)^(3/2:ℝ)
theorem rate3_pos (hj : 0 < j) : 0 < rate3 j := by unfold rate3; positivity

theorem scaled_heat {a : ℕ} (ht : unitSize i ^ (2*a) ≤ t) (hj : 0 < j) :
    Thermal.heat (j*t) 0 ≤ coldHeat/(rate3 j * unitSize i ^ (3*a)) := by
  have he := one_le_pow₀ (n := 2*a) (size_ge i)
  have hh : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hp := size_pos i
  have hq := rate3_pos hj
  apply (heat_le (one_le_mul_of_one_le_of_one_le hh (he.trans ht))).trans
  apply div_le_div_of_nonneg_left coldHeat_pos.le (by positivity)
  rw [Real.mul_rpow (by positivity) (by linarith : 0 ≤ t),rate3]
  exact mul_le_mul_of_nonneg_left ((rpow_half i a).symm.le.trans
    (Real.rpow_le_rpow (by positivity) ht (by norm_num))) (by positivity)

theorem free_small (hs : Bracket s i) (hj : 0 < j) :
    Thermal.heat (j*s) 0 ≤ coldHeat/(rate3 j * unitSize i ^ 24) :=
  scaled_heat (a := 8) (size_time hs).1 hj

theorem slow_small (hs : Bracket s i) (hj : 0 < j) :
    Thermal.heat (j*s/dyad i/2) 0 ≤ coldHeat/(rate3 j * unitSize i ^ 21) := by
  rw [show (j:ℝ)*s/dyad i/2 = j*(s/dyad i/2) by ring]
  exact scaled_heat (a := 7) (size_time_div hs) hj

theorem gradCoeff_pos : 0 < gradCoeff := by
  have := vol_pos 120
  have := zero_lt_one.trans_le reroute_ge
  unfold gradCoeff; positivity

def scarCoeff := densityCoeff * (2*vol 120 + gradCoeff) * coldHeat

theorem scarCoeff_pos : 0 < scarCoeff := by
  have := densityCoeff_pos; have := gradCoeff_pos; have := vol_pos 120; have := coldHeat_pos
  unfold scarCoeff; positivity

theorem scar_small (hs : Bracket s i) (hj : 0 < j) :
    common i * scarInf (j*s) (dyad i) ≤ scarCoeff/(rate3 j * unitSize i ^ 43) := by
  have ht := coldHeat_pos
  have hv := vol_pos 120
  have hl := gradCoeff_pos
  have hh := rate3_pos hj
  have hp := size_pos i
  have hd := densityCoeff_pos
  have hu := dyad_pos i
  have h1 := (free_small hs hj).trans (div_le_div_of_nonneg_left ht.le
    (show 0 < rate3 j * unitSize i ^ 19 by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge i) (by decide)) hh.le))
  unfold scarInf
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left (slow_small hs hj) (by positivity))) (common_pos i).le).trans_eq ?_
  rw [common_size,square_size,scarCoeff]
  field_simp

theorem exp_small : ∀ᶠ i in atTop, exp (-(chargeRate*dyad i/2)) ≤ 1/unitSize i ^ 86 := by
  have ht := (dyad_top.const_mul_atTop Dyson.Bloch.rate_pos).atTop_div_const
    (by norm_num : (0:ℝ) < 2)
  have hc := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 43).comp ht
  have hp := Dyson.Bloch.rate_pos
  filter_upwards [hc.eventually_le_const (show (0:ℝ) < (chargeRate/2)^43 by positivity)] with i hi
  have hh : (chargeRate*dyad i/2)^43 * exp (-(chargeRate*dyad i/2)) ≤ (chargeRate/2)^43 := hi
  have he : (chargeRate*dyad i/2)^43 = (chargeRate/2)^43 * unitSize i ^ 86 := by
    rw [square_size,show chargeRate * unitSize i ^ 2 / 2 = chargeRate/2 * unitSize i ^ 2 by ring,
      mul_pow,← pow_mul]
  rw [he,mul_assoc] at hh
  rw [le_div_iff₀ (pow_pos (size_pos i) _),mul_comm]
  exact le_of_mul_le_mul_left (hh.trans_eq (mul_one _).symm) (by positivity)

theorem count_bound (i : ℕ) : ((2*cutoff i+1:ℕ):ℝ) ≤ 3 * unitSize i ^ 40 := by
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,stop_size]
  linarith [one_le_pow₀ (n := 40) (size_ge i)]

def damageCoeff := 1 + 12*3*2^88*cloudCoeff*(200:ℝ)^3

theorem damageCoeff_pos : 0 < damageCoeff := by
  have := cloudCoeff_pos; unfold damageCoeff; positivity

theorem damage_small (hs : Bracket s i) (hj : j ≤ 2*cutoff i+1)
    (he : exp (-(chargeRate*dyad i/2)) ≤ 1/unitSize i ^ 86) :
    exp (-(chargeRate*dyad i/2)) + 12*(j*s)*hazard i 200 ≤ damageCoeff / unitSize i ^ 86 := by
  have ht := (Nat.cast_le (α := ℝ) |>.mpr hj).trans (count_bound i)
  have hp := size_pos i
  have hm := mul_le_mul ht (size_time hs).2 hs.pos.le (by positivity)
  refine (add_le_add he (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ) ≤ 12)) (hazard_pos _ _))).trans_eq ?_
  rw [hazard_size,damageCoeff]
  push_cast; field_simp

end Dyson.Bloch
