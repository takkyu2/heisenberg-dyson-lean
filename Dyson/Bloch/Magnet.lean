module
public import Dyson.Bloch.Wrap

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Pass Dilute Filter Topology

variable {i j k r : ℕ} {s t u h z : ℝ}

open Thermal

def price1 := upperPrice + lowPrice
def price2 := price1 + 121*zeta 3

theorem price1_pos : 0 < price1 := add_pos_of_pos_of_nonneg upperPrice_pos lowPrice_pos
theorem price2_pos : 0 < price2 := add_pos price1_pos (mul_pos (by norm_num) (zeta_pos (by norm_num)))

theorem slower {x a b : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) (he : a ≤ b) :
    x/s^b ≤ x/s^a :=
  div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _)
    (Real.rpow_le_rpow_of_exponent_le hs he)

theorem slower3 {x a : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) (he : a ≤ 3) :
    x/s^3 ≤ x/s^a := by
  simpa using slower hx hs he

theorem D1_strong : ∀ᶠ s : ℝ in atTop,
    |1/2 - m s - returnSum s 1| ≤ price1/s^(43/16:ℝ) := by
  filter_upwards [lower,upper,eventually_ge_atTop (1:ℝ)] with s hl hu hs
  have ht : 0 < s := zero_lt_one.trans_le hs
  have hd := hl.trans (slower3 lowPrice_pos hs (by norm_num : (43:ℝ)/16 ≤ 3))
  have hh := div_nonneg upperPrice_pos.le (show 0 ≤ s^(43/16:ℝ) by positivity)
  have hv := div_nonneg lowPrice_pos (show 0 ≤ s^(43/16:ℝ) by positivity)
  rw [price1,add_div,abs_le]; constructor <;> linarith

theorem D1 : ∀ᶠ s : ℝ in atTop,
    |1/2 - m s - returnSum s 1| ≤ price1/s^(66/25:ℝ) := by
  filter_upwards [D1_strong,eventually_ge_atTop (1:ℝ)] with s h hs
  exact h.trans (slower price1_pos.le hs (by norm_num))

theorem D2 : ∀ᶠ s : ℝ in atTop,
    |1/2 - m s - (bloch/s^(3/2:ℝ) + lattice/s^(5/2:ℝ))| ≤ price2/s^(66/25:ℝ) := by
  filter_upwards [D1,eventually_ge_atTop (1:ℝ)] with s h hs
  rw [price2,add_div]
  exact (abs_sub_le _ (returnSum s 1) _).trans (add_le_add h
    ((return_expansion hs).2.trans (slower3 (mul_pos (by norm_num) (zeta_pos (by norm_num))).le hs
      (by norm_num))))

theorem magnetization :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, 0 < m s ∧
      |1/2 - m s - returnSum s 1| ≤ C/s^(66/25:ℝ) ∧
      |1/2 - m s - (bloch/s^(3/2:ℝ) + lattice/s^(5/2:ℝ))| ≤ C/s^(66/25:ℝ) := by
  refine ⟨price2,price2_pos,?_⟩
  filter_upwards [D1,D2,spontaneous,eventually_ge_atTop (1:ℝ)] with s h1 h2 hm hs
  have ht := zero_lt_one.trans_le hs
  exact ⟨hm.1,h1.trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_pos (by norm_num) (zeta_pos (by norm_num))).le)
      (by positivity)),h2⟩

end Dyson.Bloch
