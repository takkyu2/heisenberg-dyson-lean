module
public import Dyson.Bloch.Ortho

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open NormedSpace

variable {α : Type} [Fintype α] [DecidableEq α]
variable {F A : RM α} {d : α → ℝ}

def synth (F : RM α) (d : α → ℝ) : RM α := Fᵀ * diagonal d * F

theorem Ortho.ff (h : Ortho F) : F * Fᵀ = 1 := by
  ext; simp [Matrix.mul_apply,h.rows,Matrix.one_apply]

theorem Ortho.tf (h : Ortho F) : Fᵀ * F = 1 := by
  ext; simp [Matrix.mul_apply,h.cols,Matrix.one_apply]

theorem Ortho.unitary (h : Ortho F) : F ∈ unitaryGroup α ℝ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  exact h.ff

theorem Ortho.transpose (h : Ortho F) : Ortho Fᵀ where
  rows := h.cols
  cols := h.rows

theorem real_spectral (h : A.IsHermitian) :
    ∃ (F : RM α) (d : α → ℝ), Ortho F ∧ A = synth F d := by
  let U := h.eigenvectorUnitary
  refine ⟨(U.val)ᵀ,h.eigenvalues,?_,?_⟩
  · apply Ortho.transpose
    have ht := mem_unitaryGroup_iff.mp U.property
    have hf := UnitaryGroup.star_mul_self U
    simp only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at ht hf
    exact ⟨fun i j => by simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun X : RM α => X i j) ht,fun i j => by
        simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun X : RM α => X i j) hf⟩
  · have he : A = U.val * diagonal h.eigenvalues * star U.val := h.spectral_theorem
    simpa only [synth,transpose_transpose,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using he

theorem synth_entry (F : RM α) (d : α → ℝ) (i j : α) :
    synth F d i j = ∑ k, d k * F k i * F k j := by
  rw [synth,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_diagonal,transpose_apply,mul_comm (F _ _)]

theorem synth_trace (h : Ortho F) (d : α → ℝ) : trace (synth F d) = ∑ i, d i := by
  rw [synth,trace_mul_cycle,h.ff,one_mul,trace_diagonal]

theorem synth_mul (h : Ortho F) (d e : α → ℝ) :
    synth F d * synth F e = synth F (fun i => d i * e i) := by
  unfold synth
  rw [mul_assoc (Fᵀ * _),← mul_assoc F,← mul_assoc F,h.ff,one_mul,
    ← mul_assoc,mul_assoc Fᵀ,diagonal_mul_diagonal]

theorem synth_pow (h : Ortho F) (d : α → ℝ) (n : ℕ) :
    (synth F d)^n = synth F (fun i => (d i)^n) := by
  induction n with
  | zero => simp [synth,h.tf]
  | succ m ih => rw [pow_succ,ih,synth_mul h]; simp only [pow_succ]

theorem synth_scale (F : RM α) (d : α → ℝ) (t : ℝ) :
    t • synth F d = synth F fun i => t * d i := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,synth_entry,synth_entry,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem synth_exp (h : Ortho F) (d : α → ℝ) :
    exp (synth F d) = synth F (fun i => Real.exp (d i)) := by
  let U : ↥(unitaryGroup α ℝ) := ⟨Fᵀ,h.transpose.unitary⟩
  have ht : (star U.val) = F := by
    simp [U,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  have he : exp (U.val * diagonal d * star U.val) =
      U.val * exp (diagonal d) * star U.val := Matrix.exp_units_conj (Unitary.toUnits U) _
  rw [ht,Matrix.exp_diagonal,Pi.exp_def] at he
  simp only [Real.exp_eq_exp_ℝ]
  exact he

theorem synth_quad (F : RM α) (d v : α → ℝ) :
    v ⬝ᵥ (synth F d *ᵥ v) = ∑ i, d i * (∑ j, F i j * v j)^2 := by
  rw [synth,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    vecMul_transpose]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  change (∑ j, F i j * v j) * (d i * (∑ j, F i j * v j)) = _
  ring

theorem synth_ray (h : Ortho F) (d : α → ℝ) (i : α) :
    F i ⬝ᵥ (synth F d *ᵥ F i) = d i := by
  rw [synth_quad]
  simp [h.rows]

end Dyson.Bloch
