module
public import Dyson.Thermal.Heat

/-! Return sums at a fixed temperature. Explicit errors are summed before
taking any zero-field limit. -/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Dyson.Thermal

def returnSum (s z : ℝ) := ∑' n : ℕ, z^(n+1)*heat (((n:ℝ)+1)*s) 0
def bondSum (s z : ℝ) := ∑' n : ℕ, z^(n+1)*gap (((n:ℝ)+1)*s)

theorem summation_error {f g e : ℕ → ℝ} {G E : ℝ}
    (hg : HasSum g G) (he : HasSum e E) (h : ∀ n, |f n - g n| ≤ e n) :
    Summable f ∧ |(∑' n, f n) - G| ≤ E := by
  have h' : ∀ n, ‖f n - g n‖ ≤ e n := by simpa only [Real.norm_eq_abs]
  have hs := Summable.of_norm_bounded he.summable h'
  have hf : Summable f := by simpa only [sub_add_cancel] using hs.add hg.summable
  refine ⟨hf,?_⟩
  rw [← hg.tsum_eq, ← hf.tsum_sub hg.summable, ← Real.norm_eq_abs, ← he.tsum_eq]
  exact le_trans (norm_tsum_le_tsum_norm hs.norm) (hs.norm.tsum_le_tsum h' he.summable)

theorem power_sum {s a : ℝ} (hs : 0 ≤ s) (ha : 1 < a) (c : ℝ) :
    HasSum (fun n : ℕ => c*(1/(((n:ℝ)+1)*s)^a)) (c*zeta a/s^a) := by
  rw [zeta_tsum ha]
  convert (((powers_summable ha).hasSum.mul_left c).div_const (s^a)) using 1
  funext n
  rw [mul_rpow (by positivity) hs]; ring

theorem third_sum {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    HasSum (fun n : ℕ => c/(((n:ℝ)+1)*s)^3) (c*zeta 3/s^3) := by
  have h := power_sum hs (show (1:ℝ) < 3 by norm_num) c
  simpa only [Real.rpow_ofNat, mul_one_div] using h

theorem return_expansion {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun n : ℕ => heat (((n:ℝ)+1)*s) 0) ∧
    |returnSum s 1 - (bloch/s^(3/2:ℝ) + lattice/s^(5/2:ℝ))| ≤ 121*zeta 3/s^3 := by
  have hs' : 0 ≤ s := by linarith
  have h := (power_sum hs' (show (1:ℝ) < 3/2 by norm_num) (1/phaseVolume)).add
    (power_sum hs' (show (1:ℝ) < 5/2 by norm_num) ((3/16)/phaseVolume))
  rw [show 1/phaseVolume*zeta (3/2) = bloch by unfold bloch; ring,
    show (3/16)/phaseVolume*zeta (5/2) = lattice by unfold lattice; ring] at h
  simp only [returnSum, one_pow, one_mul]
  apply summation_error h (third_sum hs' 121)
  exact fun n => heat_error (one_le_mul_of_one_le_of_one_le (by linarith) hs)

theorem bond_expansion {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun n : ℕ => gap (((n:ℝ)+1)*s)) ∧
    |bondSum s 1 - (zeta (5/2)/(4*phaseVolume))/s^(5/2:ℝ)| ≤ 81*zeta 3/s^3 := by
  have hs' : 0 ≤ s := by linarith
  have h := power_sum hs' (show (1:ℝ) < 5/2 by norm_num) ((1/4)/phaseVolume)
  rw [show (1/4)/phaseVolume*zeta (5/2) = zeta (5/2)/(4*phaseVolume) by ring] at h
  simp only [bondSum, one_pow, one_mul]
  apply summation_error h (third_sum hs' 81)
  exact fun n => gap_error (one_le_mul_of_one_le_of_one_le (by linarith) hs)

theorem field_limit {f : ℕ → ℝ} (hs : Summable f) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, exp (-h)^(n+1) * f n)
      (𝓝[>] 0) (𝓝 (∑' n, f n)) := by
  refine tendsto_tsum_of_dominated_convergence hs.norm ?_ ?_
  · intro n
    have he : Tendsto (fun h : ℝ => exp (-h)) (𝓝[>] 0) (𝓝 1) := by
      simpa [ContinuousWithinAt, Function.comp_def] using (Real.continuous_exp.comp continuous_neg).continuousWithinAt
        (s := Set.Ioi 0) (x := (0:ℝ))
    simpa using ((he.pow (n+1)).mul_const (f n))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    intro n
    have hh' : exp (-h) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hh))
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (exp_pos _).le hh')

theorem return_zero_field {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun h : ℝ => returnSum s (exp (-h))) (𝓝[>] 0) (𝓝 (returnSum s 1)) := by
  simpa only [returnSum, one_pow, one_mul] using field_limit (return_expansion hs).1

theorem bond_zero_field {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun h : ℝ => bondSum s (exp (-h))) (𝓝[>] 0) (𝓝 (bondSum s 1)) := by
  simpa only [bondSum, one_pow, one_mul] using field_limit (bond_expansion hs).1

end Dyson.Thermal
