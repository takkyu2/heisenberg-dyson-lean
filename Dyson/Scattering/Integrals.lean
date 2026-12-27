module
public import Dyson.Scattering.Flux

/-! Convert both singular integrals to convergent nonnegative moment sums.
The null faces at which |S|=3 are discarded only after applying Fubini. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology

namespace Dyson.Cubic

def v (n : ℕ) := u (n+1)/(2*n+1:ℝ)

theorem v_nonneg (n : ℕ) : 0 ≤ v n :=
  div_nonneg (u_nonneg _) (by positivity)

theorem v_le (n : ℕ) : v n ≤ u (n+1) :=
  div_le_self (u_nonneg _) (by linarith)

theorem u_shift : Summable fun n => u (n+1) := (summable_nat_add_iff 1).mpr u_summable
theorem v_summable : Summable v := Summable.of_nonneg_of_le v_nonneg v_le u_shift

theorem quad_power (n : ℕ) :
    mean (fun k => quadrupole k * S k ^ n) = B (n+1) - 3*C n := by
  have hy : mean (fun k => Y k ^ 2 * S k ^ n) = mean (fun k => X k ^ 2 * S k ^ n) := by
    simpa only [X_rot, S_rot] using mean_rot (fun k => X k ^ 2 * S k ^ n)
  have eq : mean (fun k => quadrupole k * S k ^ n) =
      (1/2:ℝ)*mean (fun k => X k^2 * S k^n) +
      (1/2:ℝ)*mean (fun k => Y k^2 * S k^n) - C n := by
    unfold C
    rw [← mean_scale, ← mean_scale, ← mean_add (by fun_prop) (by fun_prop),
      ← mean_sub (by fun_prop) (by fun_prop)]
    apply congrArg mean; funext k; unfold quadrupole; ring
  linarith only [eq, hy, split_B n]

theorem quad_symbol (n : ℕ) :
    mean (fun k => quadrupole k * symbol k ^ n) = (B (n+1) - 3*C n) / 3^n := by
  rw [← quad_power]
  simp only [symbol, div_pow, mean]
  simp only [div_eq_mul_inv, ← mul_assoc, integral_mul_const]
  ring

theorem quad_even (n : ℕ) :
    mean (fun k => quadrupole k * symbol k ^ (2*n)) / 3 =
      (u n - u (n+1) - 3*v n)/2 := by
  have h := B_step (2*n)
  push_cast at h
  rw [quad_symbol, v, u_eq, u_eq, Nat.mul_succ, pow_add, A_succ (2*n+1)]
  field_simp
  linear_combination 3 * h

theorem quad_odd (n : ℕ) :
    mean (fun k => quadrupole k * symbol k ^ (2*n+1)) = 0 := by
  have h := B_step (2*n+1)
  rw [(odd_vanish n).1, (odd_vanish n).2, mul_zero, add_zero, mul_zero] at h
  rw [quad_symbol, (mul_eq_zero.mp h).resolve_left (by positivity),
    (odd_vanish n).2, mul_zero, sub_zero, zero_div]

theorem symbol_odd (n : ℕ) : mean (fun k => symbol k ^ (2*n+1)) = 0 := by
  have h : ∀ j, mean (fun k => symbol k ^ j) = A j / 3^j := by
    intro j
    simp only [symbol, div_pow, mean, A]
    simp only [div_eq_mul_inv, integral_mul_const]
    ring
  rw [h, (odd_vanish n).1, zero_div]

def paired (g : Wave → ℝ) (n : ℕ) (k : Wave) :=
  g k * (1 + symbol k) / 3 * (symbol k ^ 2) ^ n

theorem paired_mean {g : Wave → ℝ} (hg : Continuous g) (n : ℕ) :
    mean (paired g n) = (mean (fun k => g k * symbol k ^ (2*n)) +
      mean (fun k => g k * symbol k ^ (2*n+1))) / 3 := by
  rw [← mean_add (by fun_prop) (by fun_prop), div_eq_inv_mul, ← mean_scale]
  apply congrArg mean; funext k; unfold paired; rw [pow_mul, pow_succ]; ring

theorem paired_one (n : ℕ) : mean (paired (fun _ => 1) n) = u n / 3 := by
  rw [paired_mean continuous_const]
  simp only [one_mul, symbol_odd, add_zero]; rfl

theorem paired_quad (n : ℕ) :
    mean (paired quadrupole n) = (u n - u (n+1) - 3*v n)/2 := by
  rw [paired_mean cont_quadrupole, quad_odd, add_zero, quad_even]

theorem paired_tsum {g : Wave → ℝ} (hg : Continuous g) (hp : ∀ k, 0 ≤ g k)
    (hs : Summable fun n => mean (paired g n)) :
    mean (fun k => g k / D k) = ∑' n, mean (paired g n) := by
  have hI : ∀ n, Integrable (paired g n) cube := by
    intro n; apply intCube; unfold paired; fun_prop
  have hn : ∀ n k, 0 ≤ paired g n k := by
    intro n k
    have : 0 ≤ 1 + symbol k := by linarith [(abs_le.mp (symbol_le k)).1]
    have := hp k
    unfold paired; positivity
  have hj : Summable fun n => ∫ k, ‖paired g n k‖ ∂cube := by
    apply (hs.mul_left (π^3)).congr; intro n
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn n _), mean]
    field_simp
  have he : (fun k => g k / D k) =ᵐ[cube] (fun k => ∑' n, paired g n k) := by
    filter_upwards [symbol_ae] with k hk
    have hb := abs_lt.mp hk
    have hs' : |symbol k ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hb.1, hb.2]
    simp only [paired, tsum_mul_left, tsum_geometric_of_abs_lt_one hs']
    rw [show D k = 3*(1-symbol k) by unfold D symbol; ring]
    have h₁ : 1 - symbol k ≠ 0 := by linarith [hb.2]
    have h₂ : 1 - symbol k ^ 2 ≠ 0 := by linarith [(abs_lt.mp hs').2]
    field_simp; ring
  unfold mean
  rw [integral_congr_ae he, ← integral_tsum_of_summable_integral_norm hI hj,
    tsum_div_const]

theorem watson_sum : watson = (∑' n, u n) / 3 := by
  have h : Summable fun n => mean (paired (fun _ => 1) n) := by
    simp_rw [paired_one]; exact u_summable.div_const 3
  unfold watson
  rw [paired_tsum continuous_const (fun _ => zero_le_one) h]
  simp_rw [paired_one, tsum_div_const]

theorem I_sum : I = ∑' n, u (n+1) := by
  have h := u_summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, u_zero] at h
  unfold I
  rw [watson_sum]
  linarith

theorem x_sum : x = (1 - 3*∑' n, v n)/2 := by
  have h := u_summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, u_zero] at h
  have hs : Summable fun n => mean (paired quadrupole n) := by
    simp_rw [paired_quad]
    exact ((u_summable.sub u_shift).sub (v_summable.mul_left 3)).div_const 2
  unfold x
  rw [paired_tsum cont_quadrupole (by intro k; unfold quadrupole; positivity) hs]
  simp_rw [paired_quad, tsum_div_const]
  rw [(u_summable.sub u_shift).tsum_sub (v_summable.mul_left 3),
    u_summable.tsum_sub u_shift, tsum_mul_left]
  linarith

theorem integrable_invD : Integrable (fun k => 1 / D k) cube := by
  by_contra h
  have hz : watson = 0 := by unfold watson mean; rw [integral_undef h, zero_div]
  have hp : 0 ≤ ∑' n, u (n+1) := tsum_nonneg (fun _ => u_nonneg _)
  rw [← I_sum, I, hz] at hp
  norm_num at hp

end Dyson.Cubic
