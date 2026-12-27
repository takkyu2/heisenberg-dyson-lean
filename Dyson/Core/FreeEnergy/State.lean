module
public import Dyson.Core.FreeEnergy.Complex
public import Dyson.Core.Sectors

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}

def size (G : Mat α) := (trace G).re
def moment (G : Mat α) : Mat α →ₗ[ℝ] ℝ where
  toFun A := (trace (G*A)).re
  map_add' A B := by simp [mul_add]
  map_smul' x A := by simp

def avg (G : Mat α) := (size G)⁻¹ • moment G

variable {G : Mat α}

@[simp] theorem moment_apply (G A : Mat α) : moment G A = (trace (G*A)).re := rfl

theorem avg_apply (G A : Mat α) : avg G A = (trace (G*A)).re / size G := by
  rw [avg, LinearMap.smul_apply,smul_eq_mul,← div_eq_inv_mul,moment_apply]

theorem avg_mul_size (hs : 0 < size G) (A : Mat α) :
    avg G A * size G = moment G A := by rw [avg_apply, div_mul_cancel₀ _ hs.ne',moment_apply]

theorem avg_one (hs : 0 < size G) : avg G 1 = 1 := by
  rw [avg_apply,mul_one]; exact div_self hs.ne'

theorem avg_smul (G : Mat α) (x : ℝ) (A : Mat α) :
    avg G ((x:ℂ) • A) = x * avg G A := by
  rw [avg_apply,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,avg_apply,mul_div_assoc]

theorem avg_eigen (hs : 0 < size G) (he : G*A = (x:ℂ) • G) : avg G A = x := by
  rw [avg_apply,he,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  exact mul_div_cancel_right₀ _ hs.ne'

theorem moment_spectral (hg : G.IsHermitian) (A : Mat α) :
    moment G A = ∑ i, hg.eigenvalues i * value hg.eigenvectorUnitary⁻¹ A i := by
  rw [moment_apply,← trace_change hg.eigenvectorUnitary⁻¹,change_product,
    spectral_inverse hg,trace,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,rd,Matrix.diagonal_mul,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  rfl

theorem size_spectral (hg : G.IsHermitian) : size G = ∑ i, hg.eigenvalues i := by
  simpa [size, value] using moment_spectral hg 1

theorem positive_diagonal (ha : A.IsHermitian) (U : BasisChange α) (i : α) :
    0 < value U (exp A) i := (Real.exp_pos _).trans_le (peierls_diagonal ha U i)

def State (G : Mat α) : Prop := G.IsHermitian ∧ 0 < size G ∧ ∀ U i, 0 ≤ value U G i

theorem State.mean (hg : State G) (A : Mat α) (h : ∀ U i, value U A i ≤ x) :
    avg G A ≤ x := by
  obtain ⟨ha,hg,hv⟩ := hg
  rw [← mul_le_mul_iff_left₀ hg,avg_mul_size hg,moment_spectral ha,
    size_spectral ha, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm x]
  apply mul_le_mul_of_nonneg_left (h _ _)
  simpa [value,spectral_inverse ha,rd] using hv ha.eigenvectorUnitary⁻¹ i

theorem thermal [Nonempty α] (ha : A.IsHermitian) : State (exp A) :=
  ⟨ha.exp,trExp_pos ha,fun U i => (positive_diagonal ha U i).le⟩

theorem square_positive (ha : A.IsHermitian) (U : BasisChange α) (i : α) :
    value U A i ^ 2 ≤ value U (A^2) i := by
  rw [value, value, sq A,change_product,Matrix.mul_apply,Complex.re_sum]
  have hc : (change U A)ᴴ = change U A := by
    change star _ = _
    rw [change_star,Matrix.star_eq_conjTranspose,ha.eq]
  have he (j : α) : ((change U A i j) * (change U A j i)).re =
      (change U A i j).re^2 + (change U A i j).im^2 := by
    have h := congrArg (fun T : Mat α => T j i) hc
    change (star (change U A i j)) = change U A j i at h
    rw [← h]
    simp only [Complex.star_def, Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  simp_rw [he]
  exact (le_add_of_nonneg_right (sq_nonneg (change U A i i).im)).trans
    (single_le_sum (f := fun j => (change U A i j).re^2+(change U A i j).im^2)
      (fun j _ => by positivity) (mem_univ i))

theorem State.square (hg : State G) (ha : A.IsHermitian) :
    0 ≤ avg G (A^2) := by
  have ht := hg.mean (-(A^2)) (x := 0) (fun U i => by
    have hh := (sq_nonneg _).trans (square_positive ha U i)
    simpa [value,change,mul_neg,neg_mul] using hh)
  simpa only [map_neg,neg_nonpos] using ht

end Dyson.Core.FreeEnergy
