module
public import Dyson.Bloch.Day

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Ports Exposure HalfPlane Sweeps Sweeps.Circuit Dilute Filter
attribute [local irreducible] Dyson.Core.Geometry.choices Dyson.Core.Geometry.debit

variable {i N U k r n m T : ℕ} {s p z δ : ℝ} {a : Circuit L}

open Pass.Track

theorem stray_small (h : Bracket s i) (hu : 0 < U) :
    stray (dt s i U) (slices i U) (radiusAt i) ≤ 1 / dyad i ^ 24 := by
  have hn : (slices i U:ℝ) ≠ 0 := (Nat.cast_pos.mpr (slices_pos i hu)).ne'
  have he : 120 * dt s i U * slices i U = 120*s := by unfold dt; field_simp
  have hi : (24*i:ℕ) + (24*i:ℕ) ≤ radiusAt i := by
    have ht : i < 2^(8*i) := Nat.lt_two_pow_self.trans_le
      (pow_le_pow_right₀ (by decide) (by omega))
    rw [radiusAt,pow_add]
    omega
  have hh : 120*s ≤ (radiusAt i:ℝ)/4 := by rw [radius_eq]; linarith [h.2,dyad_pos i,
    (show 0 ≤ dyad i ^ 8 by positivity)]
  have hl : 120*s ≤ (↑(radiusAt i-24*i:ℕ):ℝ) * Real.log 2 := by
    have hb := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) (radiusAt i-24*i))
    have hc : (radiusAt i:ℝ) ≤ 2*↑(radiusAt i-24*i:ℕ) := by exact_mod_cast (show
      radiusAt i ≤ 2*(radiusAt i-24*i) by omega)
    linarith
  have hg := Real.exp_le_exp.mpr hl
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hg
  rw [stray,scale,he,dyad,← pow_mul,mul_comm i,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans_eq ?_
  rw [← pow_add,Nat.sub_add_cancel (by omega)]


def overhead (i : ℕ) (E : ℝ) :=
  2 * common i ^ 2 + (4*Pass.fee+1)*E +
    (320*Pass.fee+40)*(1 / dyad i ^ 24 + hazard i (radiusAt i))

theorem prime_eq (L : ℕ) [NeZero L] (k : ℕ) (z : ℝ) :
    2*prime L k z = modeTerm L 1 z + defect 1 k 0 0 := by
  unfold prime modeTerm defect constantPrice heatPrice
  simp only [Nat.cast_one,div_eq_mul_inv,_root_.mul_inv_rev]; ring

theorem Room.prime_le (hl : Room L i z) (hz : z < 1) :
    2*prime L (lengthAt i) z ≤ common i := by
  rw [prime_eq,common,densityCoeff,add_mul,one_mul,← unit_rate]
  exact add_le_add (hl.heat hz (by have := NeZero.pos L; omega)) (defect_mono zero_le_one
    (fineRate_pos _).le (mul_nonneg (by linarith [spoiled_ge]) (fineRate_pos _).le))

theorem Room.overhead (hl : Room L i z) (hz : z < 1) (hs : Bracket s i) (hu : 0 < U) :
    (2*prime L (lengthAt i) z + common i)*common i +
      2*surcharge L (lengthAt i) (radiusAt i) (quarter i U) (dt s i U) z
        (hazard i (radiusAt i)) ≤ Dyson.Bloch.overhead i (err L (dt s i U) (slices i U)) := by
  have he := cost_base L (hs.time hu).time (by decide : 0 < 1) zero_le_one
    (hazard_pos i (radiusAt i)) (k := lengthAt i) (r := radiusAt i) (p := dt s i U) (z := z)
  rw [Nat.cast_one,div_one] at he
  have hg := prime_eq L (lengthAt i) z
  have hf := Pass.fee_pos
  have hd := mul_le_mul_of_nonneg_left (stray_small hs hu)
    (show 0 ≤ 320*Pass.fee+40 by positivity)
  have hh := mul_le_mul_of_nonneg_right (hl.prime_le hz) (common_pos i).le
  unfold surcharge Dyson.Bloch.overhead
  unfold defect at he hg
  unfold slices at *
  linarith only [he,hg,hd,hh]

structure Clear (i : ℕ) : Prop where
  cold : Cold i
  wide : 200 ≤ spanAt i
  cut : 2 ≤ chargeRate * dyad i
  wall : wallRate (sparseRate i) ≤ Geometry.debit

theorem clear_eventually : ∀ᶠ i in atTop, Clear i := by
  filter_upwards [cold_eventually,sparse_walls,dyad_top.eventually (eventually_ge_atTop 200),
    (dyad_top.const_mul_atTop Dyson.Bloch.rate_pos).eventually (eventually_ge_atTop 2)]
    with i hc hw hd hh
  refine ⟨hc,?_,hh,hw⟩
  have h : (200:ℝ) ≤ (spanAt i:ℝ) := by
    rw [span_eq]; exact (show (200:ℝ) ≤ dyad i from hd).trans (le_self_pow₀ (dyad_ge i) (by decide))
  exact_mod_cast h

theorem time_floor (hs : Bracket s i) : dyad i ^ 8 ≤ s :=
  (le_mul_of_one_le_left (by positivity) (by norm_num)).trans hs.1

theorem Clear.band (hc : Clear i) (hs : Bracket s i) (j : ℕ) (hj : 0 < j) :
    Band (j*s) (dyad i) :=
  ⟨mul_pos (Nat.cast_pos.mpr hj) hs.pos,hc.cut,
    ((le_self_pow₀ (dyad_ge i) (by decide)).trans (time_floor hs)).trans
      (le_mul_of_one_le_left hs.pos.le (by exact_mod_cast hj))⟩

end Dyson.Bloch
