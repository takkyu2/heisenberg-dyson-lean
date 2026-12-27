module
public import Dyson.Thermal.Zeta

/-! Two explicit antiderivative bounds on the half-line [36,∞).
All comparisons of square roots are proved before summing. -/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Dyson.Thermal

def upper (r : ℝ) : ℝ :=
  2*r^12/3 + r^11/2 + 5*r^10/24 - 7*r^8/128 + 143*r^6/3072 -
  2431*r^4/32768 + 146965*r^2/786432
def lower (r : ℝ) : ℝ := upper r - 25667195/37748736
def primitive (P : ℝ → ℝ) (r : ℝ) : ℝ := P r / (r^13 * √r)
def error (P : ℝ → ℝ) (r : ℝ) : ℝ :=
  (P r - r^11)^2 * (r+1)^27 - P (r+1)^2 * r^27

set_option maxHeartbeats 4000000 in
theorem error_sign {r : ℝ} (hr : 36 ≤ r) :
    error lower r ≤ 0 ∧ 0 ≤ error upper r := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
  unfold error lower upper
  constructor
  · rw [← neg_nonneg]
    ring_nf
    positivity
  · ring_nf
    positivity

set_option maxHeartbeats 1000000 in
theorem polynomial_bounds {r : ℝ} (hr : 36 ≤ r) :
    r^11 ≤ lower r ∧ lower r ≤ upper r ∧ upper r ≤ r^12 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
  unfold lower upper
  constructor
  · apply sub_nonneg.mp
    ring_nf; positivity
  · constructor
    · exact sub_le_self _ (by norm_num)
    · apply sub_nonneg.mp
      ring_nf; positivity

theorem bounds {P : ℝ → ℝ} (h : P = lower ∨ P = upper)
    {r : ℝ} (hr : 36 ≤ r) : r^11 ≤ P r ∧ P r ≤ r^12 := by
  obtain ⟨ha,hb,hc⟩ := polynomial_bounds hr
  rcases h with rfl | rfl
  · exact ⟨ha,hb.trans hc⟩
  · exact ⟨ha.trans hb,hc⟩

theorem primitive_tendsto {P : ℝ → ℝ} (h : P = lower ∨ P = upper) :
    Tendsto (fun n : ℕ => primitive P (n+36)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)+36) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hi) ?_ ?_
  · intro n
    have hv := (bounds h (r := (n:ℝ)+36) (by linarith)).1
    exact div_nonneg (le_trans (by positivity) hv) (by positivity)
  · intro n
    have hv := (bounds h (r := (n:ℝ)+36) (by linarith)).2
    have hw : 1 ≤ √((n:ℝ)+36) := one_le_sqrt.mpr (by linarith)
    unfold primitive
    field_simp
    exact le_trans hv (le_mul_of_one_le_right (by positivity) hw)

theorem primitive_diff {r : ℝ} (hr : 36 ≤ r) {P : ℝ → ℝ} (h : P = lower ∨ P = upper) :
    (primitive P r - 1/(r^2 * √r) ≤ primitive P (r+1) ↔ error P r ≤ 0) ∧
    (primitive P (r+1) ≤ primitive P r - 1/(r^2 * √r) ↔ 0 ≤ error P r) := by
  have h₀ : 0 < r := by linarith
  have he : primitive P r - 1/(r^2 * √r) = (P r - r^11)/(r^13 * √r) := by
    unfold primitive; field_simp
  have ha : 0 ≤ (P r - r^11)*((r+1)^13 * √(r+1)) :=
    mul_nonneg (sub_nonneg.mpr (bounds h hr).1) (by positivity)
  have hb : 0 ≤ P (r+1)*(r^13 * √r) := mul_nonneg
    (le_trans (by positivity) (bounds h (r := r+1) (by linarith)).1) (by positivity)
  have he' : error P r = ((P r - r^11)*((r+1)^13 * √(r+1)))^2 -
      (P (r+1)*(r^13 * √r))^2 := by
    unfold error
    simp only [mul_pow, sq_sqrt (by positivity : 0 ≤ r+1), sq_sqrt h₀.le]
    ring
  rw [he, he', sub_nonpos, sub_nonneg]
  unfold primitive
  rw [div_le_div_iff₀ (by positivity) (by positivity),
      div_le_div_iff₀ (show 0 < (r+1)^13 * √(r+1) by positivity) (by positivity),
      sq_le_sq₀ ha hb, sq_le_sq₀ hb ha]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem zeta_tail :
    primitive lower 36 ≤ ∑' n, term (n+35) ∧
    ∑' n, term (n+35) ≤ primitive upper 36 := by
  let F (P : ℝ → ℝ) (n : ℕ) := primitive P ((n:ℝ)+36)
  have ht := ((summable_nat_add_iff 35).mpr term_summable).tendsto_sum_tsum_nat
  have hl := (tendsto_const_nhds (x := primitive lower 36)).sub
    (primitive_tendsto (Or.inl (rfl : lower = lower)))
  have hu := (tendsto_const_nhds (x := primitive upper 36)).sub
    (primitive_tendsto (Or.inr (rfl : upper = upper)))
  rw [sub_zero] at hl hu
  have hs (n : ℕ) : F lower n - F lower (n+1) ≤ term (n+35) ∧
      term (n+35) ≤ F upper n - F upper (n+1) := by
    have hr : 36 ≤ (n:ℝ)+36 := by linarith
    have a := (primitive_diff hr (Or.inl rfl)).1.mpr (error_sign hr).1
    have b := (primitive_diff hr (Or.inr rfl)).2.mpr (error_sign hr).2
    unfold F term
    push_cast
    rw [show (n:ℝ)+1+36=n+36+1 by ring, show (n:ℝ)+35+1=n+36 by ring]
    exact ⟨by linarith only [a], by linarith only [b]⟩
  have hz (P : ℝ → ℝ) : F P 0 = primitive P 36 := by simp [F]
  constructor
  · apply le_of_tendsto_of_tendsto hl ht
    refine Eventually.of_forall fun n => ?_
    have h := sum_le_sum (s := range n) (fun i _ => (hs i).1)
    rwa [sum_range_sub' (F lower), hz] at h
  · apply le_of_tendsto_of_tendsto ht hu
    refine Eventually.of_forall fun n => ?_
    have h := sum_le_sum (s := range n) (fun i _ => (hs i).2)
    rwa [sum_range_sub' (F upper), hz] at h

end Dyson.Thermal
