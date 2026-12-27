module
public import Dyson.Core.Mass.Upper

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}
variable {y w v x A B ρ : ℝ}

theorem select_k (ha : 0 < a) (hb : a < b) :
    ∃ k : ℕ, ∃ w > 0, a^k ≤ w ∧ b^k = 64*((k:ℝ)+1)*w := by
  have hp := ha.trans hb
  have hq : a/b < 1 := (div_lt_one hp).mpr hb
  have hr := (div_pos ha hp).le
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hq).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hq)
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds (show (0:ℝ)+0 < 1/64 by norm_num))).exists
  simp only [pow_one,div_pow,← add_one_mul] at hk
  refine ⟨k,b^k/(64*((k:ℝ)+1)),by positivity,?_,by field_simp⟩
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)] at hk
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem small_window (hs : 0 < s) (hy : 0 < y) (C : ℕ) :
    ∃ z ≥ 1, ∃ m : ℕ, 0 < m ∧ ∃ a > 0,
      s = ((m:ℝ)+1)*a ∧ 2*cost a (6*C) z ≤ y/4 := by
  let z := 1 + 16/y
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hz' : 0 < z := by linarith
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨m,hm⟩ := exists_nat_gt (s*(6*C)*(1+z^2)/Real.log 2 + 1)
  rw [div_add_one h2.ne',div_lt_iff₀ h2] at hm
  have hm' : 0 < (m:ℝ) := by
    apply pos_of_mul_pos_left _ h2.le
    exact lt_trans (by positivity) hm
  refine ⟨z,hz,m,by exact_mod_cast hm',s/(m+1),by positivity,by field_simp,?_⟩
  have he : Real.exp (s/(m+1)*(6*C)*(1+z^2)) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num),div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith
  unfold cost
  rw [← mul_div_assoc,div_le_iff₀ hz']
  have he' : y/4*z = y/4+4 := by unfold z; field_simp; ring
  rw [he']; linarith

theorem absorb (hA : 0 < A) (hc : 0 < c) (hd : d ≤ c/2) :
    ∀ᶠ n in atTop, A*Real.exp (-c*side n) ≤ Real.exp (-d*(side n:ℝ)) := by
  filter_upwards [side_limit.eventually (eventually_ge_atTop (Real.log A/(c/2)))] with n hn
  rw [← Real.exp_log hA,← Real.exp_add,Real.exp_le_exp]
  have hl : 0 ≤ (side n:ℝ) := by positivity
  linarith [(div_le_iff₀ (by positivity : 0 < c/2)).mp hn,
    mul_le_mul_of_nonneg_right hd hl]

theorem thin_bound (h : A ≤ Real.exp B * (Real.exp (-(v*y)) + ρ))
    (hr : ρ ≤ Real.exp (-(v*y))) (hb : B ≤ v*y/4)
    (hx : Real.log 2 ≤ v*y/4) (hl : l ≤ v*y/4) :
    Real.exp (v*y/4) * A ≤ Real.exp (-l) := by
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hr) (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [← two_mul,← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem small_d (hb : 0 < b) (C : ℕ) (d : ℝ) :
    ∀ᶠ n in atTop, d*(side n:ℝ)/(side n:ℝ)^3*C ≤ b/2 := by
  have h1 : Tendsto (fun n => (side n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp side_limit
  filter_upwards [h1.eventually (eventually_ge_atTop (d*C/(b/2)))] with n hn
  have hv : 0 < (side n:ℝ) := by exact_mod_cast (show 0 < side n by have := side_ge n; omega)
  rw [show d*(side n:ℝ)/(side n:ℝ)^3*C = d*C/(side n:ℝ)^2 by field_simp]
  exact (div_le_iff₀ (by positivity)).mpr (by
    nlinarith [(div_le_iff₀ (by positivity : 0 < b/2)).mp hn])

end Dyson.Core.Mass
