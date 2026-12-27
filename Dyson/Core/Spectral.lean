module
public import Mathlib

/-! Finite-dimensional trace estimates in arbitrary orthonormal bases.
The operator is Hermitian. No commutation of the perturbation is needed. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Quantum
open Matrix NormedSpace

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev BasisChange (ι : Type) [Fintype ι] [DecidableEq ι] := ↥(unitaryGroup ι ℂ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rd (d : ι → ℝ) : Mat ι := diagonal fun i => (d i : ℂ)
def change (U : BasisChange ι) (A : Mat ι) : Mat ι := U.val * A * star U.val
def value (U : BasisChange ι) (A : Mat ι) (i : ι) := (change U A i i).re
def trExp (A : Mat ι) := (trace (exp A)).re
def logZ (A : Mat ι) := Real.log (trExp A)

theorem spectral {A : Mat ι} (h : A.IsHermitian) :
    A = change h.eigenvectorUnitary (rd h.eigenvalues) := h.spectral_theorem

@[simp] theorem change_mul (U V : BasisChange ι) (A : Mat ι) :
    change U (change V A) = change (U * V) A := by
  change U.val * (V.val * A * star V.val) * star U.val =
    (U.val * V.val) * A * star (U.val * V.val)
  rw [star_mul]
  simp only [mul_assoc]

@[simp] theorem change_one (A : Mat ι) : change 1 A = A := by
  change 1 * A * star (1 : Mat ι) = A
  simp

@[simp] theorem change_identity (U : BasisChange ι) : change U 1 = 1 := by
  rw [change, mul_one]
  exact mem_unitaryGroup_iff.mp U.property

theorem spectral_inverse {A : Mat ι} (h : A.IsHermitian) :
    change h.eigenvectorUnitary⁻¹ A = rd h.eigenvalues := by
  exact (congrArg (change h.eigenvectorUnitary⁻¹) (spectral h)).trans
    (by rw [change_mul, inv_mul_cancel, change_one])

theorem trace_change (U : BasisChange ι) (A : Mat ι) : trace (change U A) = trace A := by
  rw [change, trace_mul_cycle, UnitaryGroup.star_mul_self, one_mul]

theorem exp_change (U : BasisChange ι) (A : Mat ι) :
    exp (change U A) = change U (exp A) :=
  Matrix.exp_units_conj (Unitary.toUnits U) A

theorem exp_rd (d : ι → ℝ) : exp (rd d) = rd (Real.exp ∘ d) := by
  unfold rd
  rw [Matrix.exp_diagonal, Pi.exp_def]
  simp only [Function.comp_apply, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]

theorem trace_exp_spectral {A : Mat ι} (h : A.IsHermitian) :
    trace (exp A) = ((∑ i, Real.exp (h.eigenvalues i) : ℝ) : ℂ) := by
  calc
    _ = trace (exp (change h.eigenvectorUnitary (rd h.eigenvalues))) :=
      congrArg (fun X => trace (exp X)) (spectral h)
    _ = _ := by rw [exp_change, trace_change, exp_rd, rd, trace_diagonal, Complex.ofReal_sum]; rfl

theorem trExp_spectral {A : Mat ι} (h : A.IsHermitian) :
    trExp A = ∑ i, Real.exp (h.eigenvalues i) := by
  rw [trExp, trace_exp_spectral h, Complex.ofReal_re]

theorem trExp_pos [Nonempty ι] {A : Mat ι} (h : A.IsHermitian) : 0 < trExp A := by
  rw [trExp_spectral h]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem trExp_trace {A : Mat ι} (h : A.IsHermitian) : (trExp A : ℂ) = trace (exp A) := by
  rw [trExp_spectral h, trace_exp_spectral h]

theorem value_rd (U : BasisChange ι) (d : ι → ℝ) (i : ι) :
    value U (rd d) i = ∑ j, Complex.normSq (U.val i j) * d j := by
  unfold value change rd
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, star_eq_conjTranspose, conjTranspose_apply, mul_right_comm]
  simp only [Complex.star_def, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem weights_sum (U : BasisChange ι) (i : ι) :
    (∑ j, Complex.normSq (U.val i j)) = 1 := by
  have h := value_rd U (fun _ => 1) i
  have hd : rd (fun _ : ι => 1) = 1 := by simp [rd]
  simpa [value, hd, eq_comm] using h

theorem weight_le (U : BasisChange ι) (i j : ι) : ‖U.val i j‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k => Complex.normSq (U.val i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [weights_sum, Complex.normSq_eq_norm_sq] at h
  nlinarith

theorem peierls_diagonal {A : Mat ι} (h : A.IsHermitian) (U : BasisChange ι) (i : ι) :
    Real.exp (value U A i) ≤ value U (exp A) i := by
  have hs := spectral h
  generalize h.eigenvectorUnitary = V at hs
  generalize h.eigenvalues = d at hs
  rw [hs, exp_change, exp_rd, value, value, change_mul, change_mul]
  change Real.exp (value (U*V) (rd d) i) ≤ value (U*V) (rd (Real.exp ∘ d)) i
  rw [value_rd, value_rd]
  exact convexOn_exp.map_sum_le (w := fun j => Complex.normSq ((U*V).val i j))
    (p := d) (fun _ _ => Complex.normSq_nonneg _) (weights_sum _ _) (fun _ _ => Set.mem_univ _)

theorem value_sum (U : BasisChange ι) (A : Mat ι) :
    (∑ i, value U A i) = (trace A).re := by
  simp only [value, ← Complex.re_sum]
  exact congrArg Complex.re (trace_change U A)

theorem peierls {A : Mat ι} (h : A.IsHermitian) (U : BasisChange ι) :
    (∑ i, Real.exp (value U A i)) ≤ trExp A :=
  (Finset.sum_le_sum (fun i _ => peierls_diagonal h U i)).trans_eq (value_sum U _)

theorem max_basis {A : Mat ι} (h : A.IsHermitian) :
    trExp A = ∑ i, Real.exp (value h.eigenvectorUnitary⁻¹ A i) := by
  rw [trExp_spectral h]
  simp only [value, spectral_inverse h, rd, diagonal_apply_eq, Complex.ofReal_re]

theorem trExp_le {A B : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian) {c : ℝ}
    (h : ∀ U i, value U A i ≤ c + value U B i) :
    trExp A ≤ Real.exp c * trExp B := by
  let U := ha.eigenvectorUnitary⁻¹
  rw [max_basis ha]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (peierls hb U) (Real.exp_pos c).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (h U i))

theorem logZ_le [Nonempty ι] {A B : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian) {c : ℝ}
    (h : ∀ U i, value U A i ≤ c + value U B i) :
    logZ A ≤ c + logZ B := by
  have hu := Real.log_le_log (trExp_pos ha) (trExp_le ha hb h)
  rw [Real.log_mul (Real.exp_pos c).ne' (trExp_pos hb).ne', Real.log_exp] at hu
  exact hu

theorem logZ_diff [Nonempty ι] {A B : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {c : ℝ} (h : ∀ U i, |value U A i - value U B i| ≤ c) :
    |logZ A - logZ B| ≤ c := by
  have h₁ := logZ_le ha hb (c := c) (fun U i => by linarith [(abs_le.mp (h U i)).2])
  have h₂ := logZ_le hb ha (c := c) (fun U i => by linarith [(abs_le.mp (h U i)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Dyson.Core.Quantum
