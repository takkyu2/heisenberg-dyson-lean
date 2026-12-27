module
public import Dyson.Bloch.Tangent

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open NormedSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

def wt (A B : Mat ι) := (trace (exp A * B)).re
def br (B C : Mat ι) := B*C-C*B

theorem wt_one (A : Mat ι) : wt A 1 = trExp A := by rw [wt,mul_one]; rfl
theorem wt_add (A B C : Mat ι) : wt A (B+C) = wt A B + wt A C := by simp [wt,mul_add]
theorem wt_sub (A B C : Mat ι) : wt A (B-C) = wt A B - wt A C := by simp [wt,Matrix.mul_sub]
theorem wt_scale (A : Mat ι) (t : ℝ) (B : Mat ι) :
    wt A ((t:ℂ) • B) = t * wt A B := by simp [wt]
theorem wt_sum [Fintype κ] (A : Mat ι) (B : κ → Mat ι) :
    wt A (∑ i, B i) = ∑ i, wt A (B i) := by simp [wt,Finset.mul_sum]

theorem wt_change (A B : Mat ι) (U : BasisChange ι) :
    wt (change U A) (change U B) = wt A B := by
  rw [wt,exp_change,← change_product,trace_change]; rfl

theorem wt_diag (d : ι → ℝ) (B : Mat ι) :
    wt (rd d) B = ∑ i, Real.exp (d i) * (B i i).re := by
  rw [wt,exp_rd]; simp [rd,trace,← Complex.ofReal_exp]

theorem wt_decompose {A : Mat ι} (h : A.IsHermitian) (B : Mat ι) :
    wt A B = ∑ i, Real.exp (h.eigenvalues i) * value h.eigenvectorUnitary⁻¹ B i := by
  rw [← wt_change _ _ h.eigenvectorUnitary⁻¹,spectral_inverse h,wt_diag]; rfl

theorem wt_star {A : Mat ι} (h : A.IsHermitian) (B : Mat ι) :
    wt A (star B) = wt A B := by
  simp [wt_decompose h,value,← change_star,Matrix.star_apply]

theorem wt_unitary {A B : Mat ι} (h : A.IsHermitian) (hu : B ∈ unitaryGroup ι ℂ) :
    wt A B ≤ trExp A := by
  rw [wt_decompose h,trExp_spectral h]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (Real.exp_pos _).le
    (le_trans (le_abs_self _) (value_unitary _ hu _))

theorem br_change (U : BasisChange ι) (B C : Mat ι) :
    change U (br B C) = br (change U B) (change U C) := by
  unfold br
  rw [← change_product,← change_product]
  simp [change,Matrix.mul_sub,Matrix.sub_mul]

theorem wt_dir (d : ι → ℝ) (B C : Mat ι) :
    wt (rd d) (B*C) = ∑ i, ∑ j, Real.exp (d i)*(B i j*C j i).re := by
  simp only [wt_diag,Matrix.mul_apply,Complex.re_sum,Finset.mul_sum]

theorem wt_rev (d : ι → ℝ) (B C : Mat ι) :
    wt (rd d) (C*B) = ∑ i, ∑ j, Real.exp (d j)*(B i j*C j i).re := by
  rw [wt_dir,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (C _ _)]

theorem wt_br (d : ι → ℝ) (B C : Mat ι) :
    wt (rd d) (br B C) =
      ∑ i, ∑ j, (Real.exp (d i)-Real.exp (d j))*(B i j*C j i).re := by
  rw [br,wt_sub,wt_dir,wt_rev d B C]
  simp only [← sum_sub_distrib,sub_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem component (B : Mat ι) (i j : ι) :
    (B i j * star B j i).re = Complex.normSq (B i j) := by
  simp [Matrix.star_apply,Complex.mul_conj]

theorem wt_square {A : Mat ι} (h : A.IsHermitian) (B : Mat ι) :
    0 ≤ wt A (star B * B) := by
  rw [← wt_change _ _ h.eigenvectorUnitary⁻¹,spectral_inverse h,change_product,
    ← change_star,wt_rev]
  simp only [component]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)

theorem br_component (d : ι → ℝ) (B : Mat ι) (i j : ι) :
    (br (rd d) B i j * star B j i).re =
      (d i - d j) * Complex.normSq (B i j) := by
  rw [← component]
  have he : br (rd d) B i j = ((d i-d j:ℝ):ℂ) * B i j := by
    simp [br,rd,mul_sub,mul_comm]
  rw [he,mul_assoc]; simp

theorem bose_diagonal (d : ι → ℝ) (B : Mat ι) (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (bose N y + y*price N y) * wt (rd d) (br B (star B)) -
      price N y * wt (rd d) (br (br (rd d) B) (star B)) ≤ wt (rd d) (star B*B) := by
  simp only [wt_br,wt_rev d B (star B),component,br_component,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact (le_of_eq (by ring)).trans (level_pair N hy (d i) (d j) (Complex.normSq _)
    (Complex.normSq_nonneg (B i j)))

theorem bose_lower {A : Mat ι} (ha : A.IsHermitian) (B : Mat ι) (N : ℕ)
    {y : ℝ} (hy : 0 ≤ y) :
    (bose N y + y*price N y) * wt A (br B (star B)) -
      price N y * wt A (br (br A B) (star B)) ≤ wt A (star B*B) := by
  simp only [← wt_change A _ ha.eigenvectorUnitary⁻¹,br_change,← change_star,
    change_product,spectral_inverse ha]
  exact bose_diagonal _ _ _ hy

end Dyson.Bloch
