module
public import Dyson.Core.Turns.Growth
public import Dyson.Core.Turns.Vanish

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α} {s : Frame α L}

theorem link.scale (h : link s i j a b c u v) (ht : 0 ≤ t) :
    link s i j (t*a) (t*b) (t*c) (t*u) (t*v) := by
  intro l m n p q hf
  linarith [mul_nonneg ht (h l m n p q hf)]

theorem Bound.kill (h : Bound s K X Y H D) (S : Finset α) :
    Bound s (T S K) (T S X) (T S Y) (T S H) (T S D) := by
  intro i j
  simp only [T_apply]
  split
  · simpa only [div_eq_inv_mul] using (h i j).scale (by norm_num : 0 ≤ (2:ℝ)⁻¹)
  exact h i j

def restricted (S : Finset α) (K : M α) := gate S * K * takeM S

theorem Bound.restrict (h : Bound s K X Y H D) (S : Finset α) :
    Bound s (restricted S K) (restricted S X) (restricted S Y) (restricted S H) (restricted S D) := by
  intro i j
  simp only [restricted,takeM,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,gate_right,gate_left]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi,hj,↓reduceIte,mul_zero]
  · exact (h i j).scale (by norm_num)
  all_goals exact link.zero

open scoped Matrix.Norms.Operator

def derivative (S : Finset α) (K X : M α) := restricted S (past (T S K) (T S X))
def curvature (S : Finset α) (K X Y : M α) :=
  restricted S (spread (T S K) (T S X) (T S Y))

theorem Bound.renew (h : Bound s K X Y H D)
    (hp : Control S H a b) (hm : Control S D a b)
    (hk : ‖T S K‖ < 1) (hu : IsUnit (1-T S K).det) :
    Bound s (R S K) (derivative S K X) (curvature S K X Y) (R S H) (R S D) :=
  ((h.kill S).sum hk hu hp.series.2 hm.series.2).restrict S

theorem Bound.item (h : Bound s K X Y H D) (hr : 0 < s.rate) (n : ℕ) :
    |firstN K X n| ≤ trace (costN K X Y (n+1)) ∧
    |secondN K X Y n| ≤ trace (costN K X Y (n+1)) := by
  have he := ((h.power (n+1)).diagonal hr).1
  have hn := (abs_nonneg _).trans he
  have ht : (1:ℝ) ≤ n+1 := by simp
  rw [firstN,secondN,abs_div,abs_div,abs_of_nonneg hn,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  exact ⟨(div_le_self (abs_nonneg _) ht).trans he,div_le_self hn ht⟩

theorem Control.full (hp : Control S H a b) : Matrix.trace (G S H) ≤ (Fintype.card α:ℝ) * (2/a) := by
  have hu (i : α) : G S H i i ≤ 2/a :=
    le_of_tendsto' (hp.series.2 i i).tendsto_sum_nat fun n => hp.bound n i i
  simpa [Matrix.trace] using sum_le_sum (s := univ) fun i _ => hu i

theorem Bound.finite (h : Bound s K X Y H D) (hr : 0 < s.rate)
    (hp : Control S H a b) (hm : Control S D a b)
    (hk : ‖T S K‖ < 1) (hu : IsUnit (1-T S K).det)
    {F : ℕ → ℝ} (hf : ∀ n, |F n| ≤ trace (costN (R S K) (derivative S K X)
      (curvature S K X Y) (n+1))) (hn : 4*b*n ≤ 1) :
    |∑ j ∈ range n, F j| ≤ (n:ℝ)*(residue L s.rate * (2*(exp 1*Fintype.card α))) := by
  rw [← nsmul_eq_mul,← card_range n,← sum_const,card_range]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  apply (hf j).trans
  apply (((h.renew hp hm hk hu).power (j+1)).diagonal hr).2.trans
  apply mul_le_mul_of_nonneg_left _ (residue_pos _ _)
  have hh : 4*b*((j+1:ℕ):ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj)) (by have := hp.lost; positivity)).trans hn
  rw [two_mul]
  exact add_le_add (hp.trace _ hh) (hm.trace _ hh)

theorem Bound.entire (h : Bound s K X Y H D) (hr : 0 < s.rate)
    (hp : Control S H a b) (hm : Control S D a b)
    (hk : ‖T S K‖ < 1) (hu : IsUnit (1-T S K).det)
    {F : ℕ → ℝ} (hf : ∀ n, |F n| ≤ trace (costN (T S K) (T S X)
      (T S Y) (n+1))) (hs : HasSum F r) :
    |r| ≤ residue L s.rate * (2*(Fintype.card α * (2/a))) := by
  have hh := trace_sum (sum_cost (T S X) (T S Y) hk hu)
  have hx := (hasSum_nat_add_iff' 1).mpr hh
  simp only [sum_range_one,costN,Matrix.trace_zero,sub_zero] at hx
  apply le_trans (le_of_tendsto_of_tendsto' hs.tendsto_sum_nat.abs hx.tendsto_sum_nat
    (fun n => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hf i)))
  apply (((h.kill S).sum hk hu hp.series.2 hm.series.2).diagonal hr).2.trans
  apply mul_le_mul_of_nonneg_left _ (residue_pos _ _)
  rw [two_mul]
  exact add_le_add hp.full hm.full

end Dyson.Core.Turns
