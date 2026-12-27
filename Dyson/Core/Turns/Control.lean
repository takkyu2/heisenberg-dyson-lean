module
public import Dyson.Core.Turns.Mask

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α}

structure Control (S : Finset α) (H : M α) (a b : ℝ) : Prop where
  clear : Clear H
  cost : 0 < a
  lost : 0 ≤ b
  cap : b ≤ 1/4
  lower : ∀ f : α → ℝ, (∀ i, 0 ≤ f i) →
    a*norm2 f + (1-b)*norm2 (gate S *ᵥ f) ≤ f ⬝ᵥ ((1+gate S-H) *ᵥ f)

theorem diag_sq (f : α → ℝ) (i : α) : f i ^ 2 ≤ norm2 f := by
  rw [sq]; exact single_le_sum (fun j _ => mul_self_nonneg (f j)) (mem_univ i)

theorem Control.le (h : Control S H a b) (hf : ∀ i, 0 ≤ f i)
    (hh : ∀ i, ((1-T S H) *ᵥ f) i ≤ g i) :
    a*norm2 f + (1-b)*norm2 (gate S *ᵥ f) ≤ f ⬝ᵥ ((1+gate S) *ᵥ g) := by
  apply (h.lower f hf).trans
  rw [← fundamental,← Matrix.mulVec_mulVec]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hf i)
  simp only [add_mulVec,one_mulVec,Pi.add_apply,gate_mul]
  split <;> gcongr <;> exact hh _

theorem Control.bound (h : Control S H a b) (n : ℕ) (i j : α) :
    ∑ k ∈ range n, (T S H ^ k) i j ≤ 2/a := by
  let P := ∑ k ∈ range n, T S H ^ k
  let u : α → ℝ := (1:M α).col j
  let w := P.col j
  have he : ∀ i, 0 ≤ w i := by
    intro i
    simp only [w,P,col_apply,Matrix.sum_apply]
    exact sum_nonneg fun k _ => (h.clear.T S).pow k i j
  have hh : ∀ i, ((1-T S H) *ᵥ w) i ≤ u i := by
    intro i
    change ((1-T S H)*P) i j ≤ (1:M α) i j
    rw [show (1-T S H)*P = 1-T S H ^ n from by
      unfold P; exact mul_neg_geom_sum _ _]
    rw [Matrix.sub_apply];exact sub_le_self _ ((h.clear.T S).pow n i j)
  have hy : w ⬝ᵥ ((1+gate S) *ᵥ u) ≤ 2*w j := by
    rw [add_mulVec,one_mulVec,dotProduct,Fintype.sum_eq_single j]
    · simp [u,gate_mul]
      split <;> linarith [he j]
    intro i hn
    simp [u,gate_mul,hn]
  have hv := (h.le he hh).trans hy
  have ha := h.cost
  have ht := mul_nonneg (show 0 ≤ 1-b by linarith [h.cap]) (norm2_pos (gate S *ᵥ w))
  have hb : a*w j ≤ 2 := by
    by_contra! hn
    have hp : 0 < w j := pos_of_mul_pos_right (by linarith : 0 < a*w j) ha.le
    nlinarith [mul_le_mul_of_nonneg_left (diag_sq w j) ha.le, mul_lt_mul_of_pos_right hn hp]
  have hi : w i ≤ 2/a := by
    rw [le_div_iff₀ ha]
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left (diag_sq w i) ha.le, mul_lt_mul_of_pos_right hn
      (show 0 < w i by exact pos_of_mul_pos_left (by linarith : 0 < w i*a) ha.le),
      mul_le_mul_of_nonneg_left (show w j ≤ w i by nlinarith) (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [w,P,col_apply,Matrix.sum_apply] using hi

theorem sum_eq (h : Sum K P) : (1-K)*P = 1 := by
  rw [Matrix.sub_mul,one_mul]
  apply sub_eq_iff_eq_add'.mpr
  ext i j
  have hs : HasSum (fun n : ℕ => (K^(n+1)) i j) ((K*P) i j) := by
    have hh := hasSum_sum (s := univ) (f := fun k (n : ℕ) => K i k * (K^n) k j)
      (a := fun k => K i k * P k j) (fun k _ => (h k j).mul_left (K i k))
    simp only [pow_succ',Matrix.mul_apply]
    exact hh
  have he := (hasSum_nat_add_iff (f := fun n : ℕ => (K^n) i j) (g := (K*P) i j) 1).mp hs
  rw [Matrix.add_apply]
  simp only [sum_range_one,pow_zero] at he
  exact (h i j).unique he

theorem Control.series (h : Control S H a b) : IsUnit (1-T S H).det ∧ Sum (T S H) (G S H) := by
  let P : M α := Matrix.of fun i j => ∑' k : ℕ, (T S H ^ k) i j
  have hp : Sum (T S H) P := fun i j => (summable_of_sum_range_le
    (fun n => (h.clear.T S).pow n i j) (fun n => h.bound n i j)).hasSum
  have he := sum_eq hp
  have hu : IsUnit (1-T S H).det := by
    rw [isUnit_iff_ne_zero]
    have hy := congrArg Matrix.det he
    rw [det_mul,det_one] at hy
    exact left_ne_zero_of_mul (hy ▸ one_ne_zero)
  have hx := congrArg (G S H * ·) he
  rw [G,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul,mul_one] at hx
  exact ⟨hu,by rw [G,← hx];exact hp⟩

end Dyson.Core.Turns
