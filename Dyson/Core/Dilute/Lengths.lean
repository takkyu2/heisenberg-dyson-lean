module
public import Dyson.Core.Dilute.Bill

/-! One scale choice covers an entire real-temperature interval.
The physical time need not be a dyadic rational. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Dilute
open Filter Exposure Pass Ports Sweeps Sweeps.Circuit Dyson.Core.Geometry

def Bracket (s : ℝ) (i : ℕ) :=
  2^80 * dyad i ^ 8 ≤ s ∧ s ≤ 2^88 * dyad i ^ 8

def quarter (i U : ℕ) := U * lengthAt i ^ 2
def slices (i U : ℕ) := 4 * quarter i U
def dt (s : ℝ) (i U : ℕ) := s / slices i U

variable {i U : ℕ} {s : ℝ}

theorem Bracket.pos (hs : Bracket s i) : 0 < s :=
  lt_of_lt_of_le (by have := dyad_pos i; positivity) hs.1

theorem bracket_eventually {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) :
    ∀ᶠ s : ℝ in atTop, ∃ i, Bracket s i ∧ P i := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2^80 * ((2:ℝ)^8)^k)] with s hs
  have hm : 1 ≤ s/2^80 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))) hs
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hm (by norm_num : (1:ℝ) < 2^8)
  have hk' : k ≤ i := by
    by_contra! he
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2^8) he
    rw [div_lt_iff₀ (by positivity)] at hi'
    rw [Nat.succ_eq_add_one] at hh
    linarith
  rw [le_div_iff₀ (by positivity)] at hi
  rw [div_lt_iff₀ (by positivity),pow_succ] at hi'
  have he : dyad i ^ 8 = ((2:ℝ)^8)^i := by rw [dyad,← pow_mul,← pow_mul,mul_comm i]
  refine ⟨i,?_,hk i hk'⟩
  unfold Bracket; rw [he]; constructor <;> linarith

theorem radius_large (i : ℕ) : 200 ≤ radiusAt i :=
  (by decide : 200 ≤ (2:ℕ)^100).trans (pow_le_pow_right₀ (by decide) (by omega))

theorem base_overlap (i : ℕ) : 20 * radiusAt i ≤ 2^overlapAt i := by
  have he : overlapAt i = 5+(100+8*i) := by unfold overlapAt; omega
  rw [he,pow_add]
  exact Nat.mul_le_mul_right _ (by decide : 20 ≤ (2:ℕ)^5)

theorem base_allowance (i : ℕ) : allowance (overlapAt i) ≤ 24 * dyad i := by
  have ht : overlapAt i / 64 ≤ i+1 := by unfold overlapAt; omega
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  rw [pow_succ] at hh
  unfold allowance Dyson.Core.Geometry.multiplicity dyad
  linarith

theorem length_pos (i : ℕ) : 0 < lengthAt i := by unfold lengthAt; positivity

theorem slices_pos (i : ℕ) (hU : 0 < U) : 0 < slices i U := by
  have := length_pos i; unfold slices quarter; positivity

theorem Bracket.time (h : Bracket s i) (hu : 0 < U) :
    Timing (dt s i U) (quarter i U) (lengthAt i) (radiusAt i) := by
  have hk := length_pos i
  have hs := h.pos
  have hn := slices_pos i hu
  refine ⟨by unfold dt; positivity,by unfold quarter; positivity,hk,?_,?_⟩
  · refine ⟨100+4*i,?_⟩
    rw [radius,lengthAt,radiusAt,← pow_add,show 4*i+(100+4*i)=100+8*i by omega]
  · refine ⟨U,4*i,hu,?_,rfl,rfl⟩
    have hc : 4*(32*smoothCoeff) ≤ (2:ℝ)^80 := by norm_num [smoothCoeff,vol]
    have hm := (mul_le_mul_of_nonneg_right hc (show 0 ≤ dyad i ^ 8 by positivity)).trans h.1
    rw [dt,div_mul_eq_mul_div,le_div_iff₀ (by positivity),slices,quarter,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_pow,length_eq,← pow_mul,Nat.cast_ofNat,show 4*2=(8:ℕ) by rfl]
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) U)]

theorem Bracket.stray_le (h : Bracket s i) (hu : 0 < U) :
    stray (dt s i U) (slices i U) (radiusAt i) ≤ fineRate i := by
  have hn : (slices i U:ℝ) ≠ 0 := (Nat.cast_pos.mpr (slices_pos i hu)).ne'
  have he : 120 * dt s i U * slices i U = 120*s := by unfold dt; field_simp
  have hi : (12*i:ℕ) + (12*i:ℕ) ≤ radiusAt i := by
    have ht : i < 2^(8*i) := Nat.lt_two_pow_self.trans_le
      (pow_le_pow_right₀ (by decide) (by omega))
    rw [radiusAt,pow_add]
    omega
  have hh : 120*s ≤ (radiusAt i:ℝ)/4 := by rw [radius_eq]; linarith [h.2,dyad_pos i,
    (show 0 ≤ dyad i ^ 8 by positivity)]
  have hl : 120*s ≤ (↑(radiusAt i-12*i:ℕ):ℝ) * Real.log 2 := by
    have hb := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) (radiusAt i-12*i))
    have hc : (radiusAt i:ℝ) ≤ 2*↑(radiusAt i-12*i:ℕ) := by exact_mod_cast (show
      radiusAt i ≤ 2*(radiusAt i-12*i) by omega)
    linarith
  have hg := Real.exp_le_exp.mpr hl
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hg
  rw [stray,scale,he,fineRate,dyad,← pow_mul,mul_comm i,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans_eq ?_
  rw [← pow_add,Nat.sub_add_cancel (by omega)]

end Dyson.Core.Dilute
