module
public import Dyson.Core.Boxes.Slice

@[expose] public section
noncomputable section
namespace Dyson.Core.Boxes
open Finset Matrix MeasureSpin Bridge Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {L R r n N : ℕ} [NeZero L] {s b η ε c C : ℝ}
variable {k : Site L → ι} {j : Site L → κ} {g : Site L → ℝ}

def rad (n : ℕ) : ℕ := 2^(16*n)
def gate (n : ℕ) : ℕ := 2^(20*n)
def higher (n : ℕ) : ℕ := n+n/8
def spanUnit (n : ℕ) : ℝ := 2^n

theorem rad_eq (n : ℕ) : (rad n:ℝ) = spanUnit n ^ 16 := by
  rw [rad,spanUnit,Nat.cast_pow,← pow_mul,mul_comm n]; norm_num

theorem gate_eq (n : ℕ) : (gate n:ℝ) = spanUnit n ^ 20 := by
  rw [gate,spanUnit,Nat.cast_pow,← pow_mul,mul_comm n]; norm_num

theorem rad_le (n : ℕ) : rad n ≤ rad (higher n) :=
  Nat.pow_le_pow_right (by decide) (by unfold higher; omega)

theorem cap (n : ℕ) : (rad (higher n):ℝ) ≤ spanUnit n ^ 18 := by
  rw [rad,spanUnit,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold higher; omega)

theorem higher_bounds (hn : 16 ≤ n) :
    n < higher n ∧ 17*n ≤ 16*higher n ∧ higher n ≤ 2*n := by unfold higher; omega

theorem u_min (hn : 16 ≤ n) : 2 ≤ spanUnit n := by
  exact (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ n))

theorem rad_min (n : ℕ) : n ≤ rad n := by
  have he := Nat.lt_two_pow_self (n := n)
  exact he.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem top_estimate (hj : Frame (rad n) j) (hl : L ≤ gate n)
    (he : 2 ≤ c*spanUnit n^8) :
    (Fintype.card κ:ℝ) + (c/2)*L ≤ c * (L:ℝ)^3 / L^2 := by
  have hu : 0 < spanUnit n := by unfold spanUnit; positivity
  have hL : (L:ℝ) ≤ spanUnit n^20 := by rw [← gate_eq]; exact_mod_cast hl
  have hm := hj.bound
  rw [rad_eq,← pow_mul] at hm
  have hp := pow_le_pow_left₀ (by positivity) hL 2
  rw [← pow_mul] at hp
  have hh : (Fintype.card κ:ℝ) ≤ c/2*L := by
    apply le_of_mul_le_mul_right _ (show 0 < spanUnit n^(16*3) by positivity)
    apply hm.trans
    calc
      _ ≤ (L:ℝ)*spanUnit n^(20*2) := by rw [pow_succ, mul_comm]; gcongr
      _ ≤ (L:ℝ)*spanUnit n^(20*2)*(c*spanUnit n^8/2) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  rw [show c*(L:ℝ)^3 / L^2 = c*L by field_simp]
  linarith

omit [NeZero L] in
theorem middle (hn : 16 ≤ n) (hl : gate n < L) :
    rad (higher n) ≤ L ∧ 1 ≤ ((spanUnit n)⁻¹)^4 * (rad (higher n):ℝ) := by
  have h2 := u_min hn
  have h1 : 1 ≤ spanUnit n := by linarith
  have hp : 0 < spanUnit n := by linarith
  have hg : spanUnit n ^ 20 < L := by rw [← gate_eq]; exact_mod_cast hl
  constructor
  · exact_mod_cast (cap n).trans ((pow_le_pow_right₀ h1 (by decide : 18 ≤ 20)).trans hg.le)
  · rw [inv_pow,inv_mul_eq_div,one_le_div (by positivity)]
    apply le_trans (b := (rad n:ℝ))
    · rw [rad_eq]; exact pow_le_pow_right₀ h1 (by decide)
    exact_mod_cast rad_le n

theorem middle_estimate (hj : Frame (rad n) j) (hn : 16 ≤ n) (hl : gate n < L)
    (hc : c ≤ 2) :
    Fintype.card κ + (c/2)*(L:ℝ) ≤ ((spanUnit n)⁻¹)^2*L^3/(rad (higher n):ℝ)^2 := by
  have h2 := u_min hn
  have h1 : 1 ≤ spanUnit n := by linarith
  have hp : 0 < spanUnit n := by linarith
  have hg : spanUnit n ^ 20 < L := by rw [← gate_eq]; exact_mod_cast hl
  have hn' : 0 < (rad (higher n):ℝ) := by unfold rad; positivity
  let A := spanUnit n ^ 2 * (rad (higher n):ℝ)^2
  have ht : 2*A ≤ spanUnit n^40 := by
    unfold A
    apply (mul_le_mul h2 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (cap n) 2) (sq_nonneg _)) (by positivity) hp.le).trans
    rw [← pow_mul,← pow_add,← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have hm : 2*Fintype.card κ*A ≤ (L:ℝ)^3 := by
    rw [mul_right_comm, mul_comm _ (Fintype.card κ:ℝ)]
    apply le_trans _ hj.bound
    rw [rad_eq,← pow_mul]
    exact mul_le_mul_of_nonneg_left (ht.trans (pow_le_pow_right₀ h1 (by decide))) (by positivity)
  have hm' : L*A ≤ (L:ℝ)^3/2 := by
    have he : 2*A ≤ (L:ℝ)^2 :=
      ht.trans (by simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hg.le 2)
    nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) L)]
  have ha : 0 < A := by unfold A; positivity
  rw [show ((spanUnit n)⁻¹)^2*L^3/(rad (higher n):ℝ)^2 = (L:ℝ)^3/A by
    unfold A; field_simp,le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (L:ℝ)*A by positivity)]

def allowance (η C : ℝ) (n : ℕ) := η + 64*(C/Real.log 2)/n

theorem log_unit (n : ℕ) :
    Real.log (1/(spanUnit n)⁻¹) = n * Real.log 2 := by
  rw [one_div,inv_inv,spanUnit,Real.log_pow]

theorem allowance_dec (hC : 0 < C) (hn : 16 ≤ n) (η : ℝ) :
    allowance η C (higher n) + 2*(C/Real.log (1/(spanUnit n)⁻¹)) ≤ allowance η C n := by
  obtain ⟨hs,hm,_⟩ := higher_bounds hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < (higher n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 17*(n:ℝ) ≤ 16*(higher n:ℝ) := by exact_mod_cast hm
  rw [allowance,allowance,log_unit,add_assoc,add_le_add_iff_left]
  field_simp
  linarith

theorem allowance_min (hC : 0 < C) (n : ℕ) (η : ℝ) : η ≤ allowance η C n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact le_add_of_nonneg_right (by positivity)

theorem allowance_lim (η C : ℝ) : Tendsto (allowance η C) atTop (𝓝 η) := by
  simpa using! (tendsto_const_nhds (x := η)).add
    ((tendsto_const_nhds (x := 64*(C/Real.log 2))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

end Dyson.Core.Boxes
