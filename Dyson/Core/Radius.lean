module
public import Dyson.Core.Levels
public import Dyson.Core.Magnetization

/-! Total-spin upper tail for the interacting zero-field Gibbs state.
We sum over distinct eigenvalues r of M² with their trace weights, and
measure J by the inverse of J ↦ J(J+1). -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Angular
open Quantum Finset Filter Topology

variable (L : ℕ) [NeZero L]

theorem joint_marginal (s r : ℝ) :
    ∑ q ∈ values (mag (α := Site L)), joint L s r q = spinSquaredLaw L s r :=
  sphere_marginal _ _

theorem top_sum (s r : ℝ) (f : ℝ → ℝ) {q : ℝ} (hq : joint L s r q ≠ 0) :
    ∃ N : ℕ, (N:ℝ) = 2 * radius r ∧
      (∑ x ∈ values (mag (α := Site L)), f x * joint L s r x) =
        (∑ i ∈ range (N+1), f (radius r - i)) * joint L s r (radius r) := by
  obtain ⟨N,hN,huniform⟩ := joint_uniform L s r q hq
  have ht : joint L s r (radius r) ≠ 0 := by
    rw [(joint_support L s r q hq).2.2.2]; exact hq
  let d : ℕ → ℝ := fun i => radius r - i
  have hd : Function.Injective d := by
    intro i j he
    unfold d at he
    exact_mod_cast (show (i:ℝ) = j by linarith)
  have hi : (range (N+1)).image d ⊆ values (mag (α := Site L)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_contra hn
    exact ht ((huniform i (Nat.le_of_lt_succ (mem_range.mp hi))).symm.trans (sector_off _ _ hn))
  have ho : ∀ x ∈ values (mag (α := Site L)), x ∉ (range (N+1)).image d →
      f x * joint L s r x = 0 := by
    intro x _ hx
    by_cases hw : joint L s r x = 0
    · rw [hw,mul_zero]
    exfalso
    obtain ⟨_,_,⟨i,hx',_⟩,_⟩ := ladder_classification (joint_shift L s r) (joint_bound L s r) hw
    have hb := (abs_le.mp (joint_support L s r x hw).1).1
    apply hx
    have hl : (i:ℝ) ≤ N := by linarith
    exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hl)),
      by unfold d; linarith⟩
  refine ⟨N,hN,?_⟩
  rw [← sum_subset hi ho, sum_image hd.injOn, Finset.sum_mul]
  exact sum_congr rfl (fun i hi => by
    unfold d; rw [huniform i (Nat.le_of_lt_succ (mem_range.mp hi))])

theorem sphere_top (s r : ℝ) :
    spinSquaredLaw L s r = (2 * radius r + 1) * joint L s r (radius r) := by
  by_cases h : ∃ q, joint L s r q ≠ 0
  · obtain ⟨q,hq⟩ := h
    obtain ⟨N,hN,hs⟩ := top_sum L s r (fun _ => 1) hq
    simpa only [one_mul, joint_marginal, sum_const, card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one, hN] using hs
  · push Not at h
    rw [← joint_marginal]
    simp [h]

theorem sphere_weight_nonneg (s r : ℝ) : 0 ≤ spinSquaredLaw L s r :=
  sphere_nonneg (torusOp_hermitian _ _ _) _

theorem sphere_weight_total (s : ℝ) : ∑ r ∈ radiiSq (Site L), spinSquaredLaw L s r = 1 :=
  sphere_total (torusOp_hermitian _ _ _)

theorem sphere_mgf_bound (s h : ℝ) :
    (∑ r ∈ radiiSq (Site L), Real.exp (h * radius r) * spinSquaredLaw L s r) ≤
      ((L:ℝ)^3 + 1) * Real.exp (phiL L s h * (L:ℝ)^3) := by
  rw [← joint_mgf, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [sphere_top]
  have hn (q : ℝ) : 0 ≤ Real.exp (h*q) * joint L s r q :=
    mul_nonneg (Real.exp_pos _).le (joint_nonneg _ _ _ _)
  by_cases ht : joint L s r (radius r) = 0
  · rw [ht, mul_zero, mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg (fun q _ => hn q))
  have hb := (joint_support L s r (radius r) ht).2.1
  rw [mul_left_comm]
  exact mul_le_mul (by linarith) (single_le_sum (fun q _ => hn q)
    (joint_top_mem L s r (radius r) ht)) (hn _) (by positivity)

def radiusUpper (s ε : ℝ) :=
  ∑ r ∈ radiiSq (Site L), if (m s+ε)*(L:ℝ)^3 < radius r then spinSquaredLaw L s r else 0

theorem radius_chernoff (s ε h : ℝ) (hh : 0 < h) :
    radiusUpper L s ε ≤ ((L:ℝ)^3 + 1) *
      Real.exp ((phiL L s h - h*(m s+ε)) * (L:ℝ)^3) := by
  rw [sub_mul, Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ (sphere_mgf_bound L s h)
  unfold radiusUpper
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro r _
  split
  next hr =>
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sphere_weight_nonneg L s r)
    rw [Real.exp_le_exp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hr.le hh.le
  next => rw [zero_mul]; exact mul_nonneg (Real.exp_pos _).le (sphere_weight_nonneg _ _ _)

theorem absorb_volume {c : ℝ} (hc : 0 < c) {V : ℝ} (_hv : 0 ≤ V) :
    V + 1 ≤ (1 + 1/c) * Real.exp (c*V) := by
  have hv : 1 ≤ Real.exp (c*V) := Real.one_le_exp (by positivity)
  have hx : V ≤ 1/c * Real.exp (c*V) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith [Real.add_one_le_exp (c*V)]
  linarith

theorem radius_upper {s : ℝ} (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ > 0, ∃ c > 0, ∀ᶠ n in atTop,
      radiusUpper (side n) s ε ≤ C₀ * Real.exp (-c * (side n:ℝ)^3) := by
  obtain ⟨h,hp,_,he⟩ := tilt_cutoff hs (show 0 < ε/2 by positivity)
  let c := h*ε/4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨1 + 1/c,by positivity,c,hc,?_⟩
  filter_upwards [he] with n hn
  apply (radius_chernoff _ _ _ _ hp).trans
  apply (mul_le_mul_of_nonneg_right (absorb_volume hc (volume_pos _).le) (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold c; linarith) (volume_pos _).le

end Dyson.Core.Angular
