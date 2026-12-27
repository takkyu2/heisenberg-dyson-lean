module
public import Dyson.Core.Dilute.Volume

/-! Polynomial dependence of the bad-geometry event on the
initial radius and the six-point test parameter. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Finset Exposure Pass Ports Sweeps Sweeps.Circuit Dyson.Core.Geometry

attribute [local irreducible] Dyson.Core.Geometry.choices Dyson.Core.Geometry.debit

def wallCoeff := 2*(choices:ℝ)^4/Geometry.debit
def nearCoeff := vol 41 ^ 6
def badCoeff := 27*nearCoeff + 41^3*wallCoeff + 4*(nearCoeff + vol (20*20)*wallCoeff)

theorem wallCoeff_pos : 0 ≤ wallCoeff := by
  have := Geometry.debit_pos; unfold wallCoeff; positivity

theorem nearCoeff_pos : 0 ≤ nearCoeff := by unfold nearCoeff; positivity

theorem badCoeff_pos : 0 ≤ badCoeff := by
  have := wallCoeff_pos
  have := nearCoeff_pos
  have := vol_pos (20*20)
  unfold badCoeff; positivity

theorem bad_bill (b : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    badBound b r ≤ badCoeff * (r:ℝ)^3 * b^6 := by
  have hh : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht : vol r ≤ 27 * (r:ℝ)^3 := by
    apply le_trans (pow_le_pow_left₀ (a := 2*(r:ℝ)+1) (by positivity)
      (show 2*(r:ℝ)+1 ≤ 3*r by linarith) 3)
    exact le_of_eq (by ring)
  have hu : vol (20*r) ≤ 41^3 * (r:ℝ)^3 := by
    unfold vol
    push_cast
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (show 2*(20*(r:ℝ))+1 ≤ 41*r by linarith) 3)
    rw [mul_pow]
  have he (s : ℕ) : wallBill b s = vol (20*s)*wallCoeff*b^6 := by
    unfold wallBill wallRate wallCoeff; ring
  have hf : nearBill b = nearCoeff*b^6 := rfl
  have hm := one_le_pow₀ (n := 3) hh
  have ha := mul_le_mul_of_nonneg_right ht nearCoeff_pos
  have hb := mul_le_mul_of_nonneg_right hu wallCoeff_pos
  have hc := le_mul_of_one_le_right (add_nonneg nearCoeff_pos
    (mul_nonneg (vol_pos (20*20)).le wallCoeff_pos)) hm
  rw [badBound,hf,he,he,badCoeff]
  have hg : vol r * nearCoeff + vol (20*r)*wallCoeff +
      4*(nearCoeff+vol (20*20)*wallCoeff) ≤ badCoeff * (r:ℝ)^3 := by
    unfold badCoeff; linarith
  unfold badCoeff at hg
  linarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ b^6 by positivity)]

def dyad (i : ℕ) := (2:ℝ)^i
def smallRate (i : ℕ) := 1 / dyad i ^ 6
def fineRate (i : ℕ) := 1 / dyad i ^ 12
def testsAt (i : ℕ) := 12*i+1
def lengthAt (i : ℕ) := 2^(4*i)
def radiusAt (i : ℕ) := 2^(100+8*i)
def overlapAt (i : ℕ) := 105+8*i

theorem dyad_pos (i : ℕ) : 0 < dyad i := by unfold dyad; positivity
theorem dyad_ge (i : ℕ) : 1 ≤ dyad i := one_le_pow₀ (by norm_num)
theorem smallRate_pos (i : ℕ) : 0 < smallRate i := by
  have := dyad_pos i; unfold smallRate; positivity
theorem fineRate_pos (i : ℕ) : 0 < fineRate i := by
  have := dyad_pos i; unfold fineRate; positivity

theorem length_eq (i : ℕ) : (lengthAt i : ℝ) = dyad i ^ 4 := by
  rw [lengthAt,Nat.cast_pow,Nat.cast_ofNat,dyad,← pow_mul,mul_comm]

theorem radius_eq (i : ℕ) : (radiusAt i : ℝ) = 2^100 * dyad i ^ 8 := by
  rw [radiusAt,Nat.cast_pow,Nat.cast_ofNat,pow_add,dyad,← pow_mul,mul_comm 8]

def spoiled := 1 + badCoeff * (2^100)^3 * (Real.exp 512)^6

theorem spoiled_ge : 1 ≤ spoiled :=
  le_add_of_nonneg_right (by have := badCoeff_pos; positivity)

theorem spoil_le (i : ℕ) : spoil (smallRate i) (testsAt i) (radiusAt i) ≤
    spoiled * fineRate i := by
  have ht : (1/2:ℝ)^(testsAt i) ≤ fineRate i := by
    rw [testsAt,one_div,inv_pow,fineRate,one_div,dyad,← pow_mul,mul_comm i]
    simpa only [one_div] using (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(12*i))
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
  rw [spoil]
  refine (add_le_add ht (bad_bill _ (r := radiusAt i)
    (by unfold radiusAt; exact Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans_eq ?_
  rw [radius_eq,spoiled,inflated,smallRate,fineRate]
  have := dyad_pos i
  field_simp

end Dyson.Core.Dilute
