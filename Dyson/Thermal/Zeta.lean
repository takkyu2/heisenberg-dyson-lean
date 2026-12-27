module
public import Mathlib

/-! Real Dirichlet series in the physical range. We retain the connection
to the Riemann zeta function in Mathlib. -/

@[expose] public section
noncomputable section
open Real Filter Topology

namespace Dyson.Thermal

def zeta (a : ℝ) := (riemannZeta (a : ℂ)).re

theorem powers_summable {a : ℝ} (ha : 1 < a) :
    Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^a) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr ha)

theorem zeta_tsum {a : ℝ} (ha : 1 < a) :
    zeta a = ∑' n : ℕ, 1 / ((n:ℝ)+1)^a := by
  have h : riemannZeta (a : ℂ) = ((∑' n : ℕ, 1 / ((n:ℝ)+1)^a : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using ha), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  exact congrArg Complex.re h

theorem zeta_pos {a : ℝ} (ha : 1 < a) : 0 < zeta a := by
  rw [zeta_tsum ha]
  exact (powers_summable ha).tsum_pos (fun n => by positivity) 0 (by norm_num)

theorem pow_five {r : ℝ} (hr : 0 < r) : r ^ (5/2:ℝ) = r^2 * √r := by
  rw [show (5/2:ℝ) = (↑(2:ℕ):ℝ) + 1/2 by norm_num, rpow_add hr,
    rpow_natCast, sqrt_eq_rpow]

theorem pow_three {r : ℝ} (hr : 0 < r) : r ^ (3/2:ℝ) = r * √r := by
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add hr, rpow_one, sqrt_eq_rpow]

def term (n : ℕ) : ℝ := 1 / (((n:ℝ)+1)^2 * √((n:ℝ)+1))

theorem zeta_five : zeta (5/2) = ∑' n, term n := by
  rw [zeta_tsum (by norm_num)]
  exact tsum_congr fun _ => by rw [pow_five (by positivity)]; rfl

theorem term_summable : Summable term := by
  apply (powers_summable (show (1:ℝ) < 5/2 by norm_num)).congr
  intro n
  rw [pow_five (by positivity)]
  rfl

end Dyson.Thermal
