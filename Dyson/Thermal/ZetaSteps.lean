module
public import Dyson.Thermal.ZetaTail

/-! Verify successive decimal lower endpoints using only integer squares. -/

@[expose] public section
noncomputable section
open Real Finset
namespace Dyson.Thermal

def Encloses (n s : ℕ) : Prop :=
  (s:ℝ)/10^26 ≤ ∑ i ∈ range n, term i ∧
    ∑ i ∈ range n, term i ≤ ((s:ℝ)+n)/10^26

theorem empty_sum : Encloses 0 0 := by simp [Encloses]

theorem square_term (n : ℕ) :
    term n ^ 2 * ((n:ℝ)+1)^5 = 1 := by
  unfold term
  rw [div_pow, mul_pow, sq_sqrt (by positivity)]
  field_simp

theorem enclose_step {n s : ℕ} (a : ℕ) (h : Encloses n s)
    (ha : a^2*(n+1)^5 ≤ 10^52 ∧ 10^52 ≤ (a+1)^2*(n+1)^5) :
    Encloses (n+1) (s+a) := by
  have hl : (a:ℝ)^2*((n:ℝ)+1)^5 ≤ 10^52 := by exact_mod_cast ha.1
  have hu : (10:ℝ)^52 ≤ (a+1:ℝ)^2*((n:ℝ)+1)^5 := by exact_mod_cast ha.2
  have hn : 0 ≤ term n := by unfold term; positivity
  have hz : 0 < ((n:ℝ)+1)^5 := by positivity
  have hlo : (a:ℝ)/10^26 ≤ term n := by
    apply (sq_le_sq₀ (by positivity) hn).mp
    apply (mul_le_mul_iff_left₀ hz).mp
    rw [square_term]
    linarith only [hl]
  have hhi : term n ≤ ((a:ℝ)+1)/10^26 := by
    apply (sq_le_sq₀ hn (by positivity)).mp
    apply (mul_le_mul_iff_left₀ hz).mp
    rw [square_term]
    linarith only [hu]
  unfold Encloses
  rw [sum_range_succ]
  push_cast
  constructor <;> linarith only [h.1,h.2,hlo,hhi]

end Dyson.Thermal
