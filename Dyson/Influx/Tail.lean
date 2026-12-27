module
public import Dyson.Influx.Average
public import Dyson.Thermal.Walk

@[expose] public section
noncomputable section
namespace Dyson.Influx
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Thermal (heat spectral gap returnSum bondSum)
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}

def periods (s : ℝ) := ⌈s^4⌉₊
def tailPrice := Bloch.coldHeat * Thermal.zeta (9/8)
theorem tail_pos : 0 < tailPrice :=
  mul_pos Bloch.coldHeat_pos (Thermal.zeta_pos (by norm_num))

theorem point_bound (hs : 1 ≤ s) (j : ℕ) :
    heat (((↑(j+periods s):ℝ)+1)*s) 0 ≤
      Bloch.coldHeat/s^3*(1/((j:ℝ)+1)^(9/8:ℝ)) := by
  have hp : 0 < s := by linarith
  apply (Bloch.heat_le (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (j+periods s)]) hs)).trans
  rw [show Bloch.coldHeat/s^3*(1/((j:ℝ)+1)^(9/8:ℝ)) =
    Bloch.coldHeat/(((j:ℝ)+1)^(9/8:ℝ)*s^3) by ring]
  apply div_le_div_of_nonneg_left Bloch.coldHeat_pos.le (by positivity)
  let a := (↑(j+periods s):ℝ)+1
  have h₁ : (j:ℝ)+1 ≤ a := by simp [a]
  have h₂ : s^4 ≤ a := (Nat.le_ceil (s^4)).trans (by unfold a periods;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j])
  have ha : 0 ≤ a := by unfold a;positivity
  rw [Real.mul_rpow ha hp.le,show (3/2:ℝ) = 9/8+3/8 by norm_num,Real.rpow_add (by unfold a;positivity : 0 < a)]
  rw [mul_assoc (a^(9/8:ℝ))]
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ (by norm_num))
    _ (by positivity) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    h₂ (by norm_num : (0:ℝ) ≤ 3/8)) (by positivity))
  rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_add hp,← Real.rpow_natCast];norm_num

theorem tail_control (hs : 1 ≤ s) {f : ℕ → ℝ}
    (h : ∀ j : ℕ, f j ∈ Set.Icc (0:ℝ) (heat (((j:ℝ)+1)*s) 0)) :
    |(∑' j, f j) - ∑ j ∈ range (periods s), f j| ≤ tailPrice/s^3 := by
  have hf := Summable.of_nonneg_of_le (fun j => (h j).1) (fun j => (h j).2)
    (Thermal.return_expansion hs).1
  rw [← hf.sum_add_tsum_nat_add (periods s),add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg (fun j => (h _).1))]
  have ht := (Thermal.powers_summable (show (1:ℝ)<9/8 by norm_num)).mul_left
    (Bloch.coldHeat/s^3)
  apply le_trans ((hf.comp_injective (add_left_injective (periods s))).tsum_le_tsum
    (fun j => (h _).2.trans (point_bound hs j)) ht)
  rw [tsum_mul_left,← Thermal.zeta_tsum (by norm_num),tailPrice];exact le_of_eq (by ring)

theorem tails (hs : 1 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |returnSum s z - returns s z (periods s)| ≤ tailPrice/s^3 ∧
    |bondSum s z - Gas.bond s z (periods s)| ≤ tailPrice/s^3 := by
  have hx (j : ℕ) : 0 ≤ ((j:ℝ)+1)*s := mul_nonneg (by positivity) (by linarith)
  constructor
  · apply tail_control hs;intro j
    have ho := Thermal.heat_origin_nonneg (((j:ℝ)+1)*s)
    exact ⟨mul_nonneg (pow_nonneg hz.1 _) ho,mul_le_of_le_one_left ho (pow_le_one₀ hz.1 hz.2)⟩
  · apply tail_control hs;intro j
    have ho := Thermal.gap_nonneg (((j:ℝ)+1)*s)
    exact ⟨mul_nonneg (pow_nonneg hz.1 _) ho,(mul_le_of_le_one_left ho
      (pow_le_one₀ hz.1 hz.2)).trans (sub_le_self _ (Thermal.heat_nonnegative (hx j) _))⟩

end Dyson.Influx
