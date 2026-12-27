module
public import Dyson.Core.Sizing.Grade

@[expose] public section
noncomputable section
namespace Dyson.Core.Sizing
open Finset Matrix Filter Topology Real Dyson.Core.Geometry Dilute Bridge Arch Shelter BoxFlux Revelation Sweeps Rough
open scoped Classical

set_option linter.unusedSectionVars false
variable {L d j m n i : ℕ} {p s z t v w c b : ℝ} {f g : ℕ → ℝ} {r q : ℤ}

def count (L : ℕ) := seed L ^ 88000
def cap (L : ℕ) := a L ^ 2000
def rate (L : ℕ) := a L / L
def delay (L : ℕ) := 1 / (L:ℝ)^100
def length (d L : ℕ) := rangeAt d (index L)
def damping (c : ℝ) (L : ℕ) := √(64*(L:ℝ)^3/c)

theorem seed_length : ∀ᶠ L : ℕ in atTop,
    seed L ^ 100000 ≤ L ∧ L ≤ seed L ^ 100001 := by
  filter_upwards [eventually_gt_atTop 0, index_top.eventually (eventually_ge_atTop 100000)]
    with L hL hi
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨ha,hb⟩ := lower_dyadic L
  rw [← pow_succ'] at hb
  unfold seed index at *
  rw [← pow_mul,← pow_mul]
  constructor
  · exact (Nat.pow_le_pow_right (by decide) (by omega)).trans ha
  exact hb.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem side_grade : Grade Nat.cast 100001 := by
  filter_upwards [seed_length] with L h
  rw [abs_of_nonneg (Nat.cast_nonneg _),show (100001:ℤ) = (↑(100001:ℕ)) by rfl,
    _root_.zpow_natCast]
  unfold a
  exact_mod_cast h.2

theorem side_recip : Grade (fun L : ℕ => (L:ℝ)⁻¹) (-100000) := by
  filter_upwards [seed_length] with L h
  rw [abs_of_nonneg (by positivity),_root_.zpow_neg,
    show (100000:ℤ) = (↑(100000:ℕ)) by rfl,_root_.zpow_natCast]
  apply inv_anti₀ (by have := a_pos L;positivity) (by unfold a;exact_mod_cast h.1)

theorem index_grade : Grade (fun L => index L) 1 := by
  filter_upwards with L
  rw [abs_of_nonneg (Nat.cast_nonneg _), zpow_one]
  unfold a seed
  exact_mod_cast (Nat.lt_two_pow_self (n:=index L)).le

theorem log_grade : Grade (fun L : ℕ => Nat.log 2 L) 3 := by
  apply Grade.down ((index_grade.add (Grade.const 1)).mult 100000)
  filter_upwards with L
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  norm_cast
  unfold index
  omega

theorem count_eq (L : ℕ) : (count L:ℝ) = a L ^ 88000 := by rw [count,a,Nat.cast_pow]

theorem count_grade : Grade (fun L => count L) 88000 := by
  simp only [count_eq]
  exact Grade.base.pow 88000

theorem count_recip : Grade (fun L => (count L:ℝ)⁻¹) (-88000) := by
  simp only [count_eq]
  exact Grade.recip.invPow 88000

theorem cap_grade : Grade cap 2000 := Grade.base.pow 2000

theorem rate_grade : Grade rate (-99999) := Grade.base.frac side_recip

theorem rate_recip : Grade (fun L => (rate L)⁻¹) 100000 := by
  simp only [rate,inv_div]
  exact side_grade.frac Grade.recip

theorem length_grade (d : ℕ) : Grade (fun L => length d L) 130 := by
  simp only [length,rangeAt,unitAt,Geometry.stride,mul_comm 128, pow_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ha : Grade (fun L => (2:ℝ)^index L) 1 := by
    simpa only [Grade,a,seed,Nat.cast_pow,Nat.cast_ofNat] using Grade.base
  exact ((ha.pow 128).mult d).mult 20

theorem vol_grade {x : ℕ → ℕ} (h : Grade (fun L => (x L:ℝ)) r) (t : ℕ) :
    Grade (fun L => vol (t*x L)) ((max (1+(1+r)) 1 + 1)*3) := by
  simp only [vol,Nat.cast_mul]
  exact (((h.mult t).mult 2).add (Grade.const 1)).pow 3

theorem ball_grade (d t : ℕ) : Grade (fun L => vol (t*length d L)) 399 :=
  vol_grade (length_grade d) t

end Dyson.Core.Sizing
