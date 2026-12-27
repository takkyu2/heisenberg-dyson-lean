module
public import Dyson.Core.FreeEnergy.Reduction

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Finset Matrix Quantum NormedSpace Filter Topology
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
variable {A B D : Mat α} {s x y z t c : ℝ} {n : ℕ}
open scoped Kronecker
variable {G H : Mat α} {P Q : Mat ι}

theorem trace_real (ha : A.IsHermitian) : (size A:ℂ) = trace A := by
  have ht : star (trace A) = trace A := by rw [← trace_conjTranspose,ha.eq]
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im ht
    simp only [Complex.star_def,Complex.conj_im] at h
    rw [Complex.ofReal_im]; linarith

theorem product_real (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((moment A B):ℂ) = trace (A*B) := by
  have ht : star (trace (A*B)) = trace (A*B) := by
    rw [← trace_conjTranspose,conjTranspose_mul,ha.eq,hb.eq,trace_mul_comm]
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im ht
    simp only [Complex.star_def,Complex.conj_im] at h
    rw [Complex.ofReal_im]; linarith

theorem size_kron (ha : A.IsHermitian) (hp : P.IsHermitian) :
    size (A ⊗ₖ P) = size A * size P := by
  rw [size,trace_kronecker,← trace_real ha,← trace_real hp,← Complex.ofReal_mul,Complex.ofReal_re]

theorem kron_h (ha : A.IsHermitian) (hp : P.IsHermitian) : (A ⊗ₖ P).IsHermitian := by
  rw [IsHermitian,conjTranspose_kronecker,ha.eq,hp.eq]

theorem avg_kron (hg : G.IsHermitian) (hp : P.IsHermitian) (ha : A.IsHermitian)
    (hq : Q.IsHermitian) :
    avg (G ⊗ₖ P) (A ⊗ₖ Q) = avg G A * avg P Q := by
  rw [avg_apply,← mul_kronecker_mul,trace_kronecker,← product_real hg ha,
    ← product_real hp hq,← Complex.ofReal_mul,Complex.ofReal_re,size_kron hg hp,← div_mul_div_comm,avg_apply,avg_apply]
  rfl

theorem avg_l (hg : State G) (hp : State P) (ha : A.IsHermitian) :
    avg (G ⊗ₖ P) (left ι A) = avg G A := by
  change avg _ (A ⊗ₖ (1:Mat ι)) = _
  rw [avg_kron hg.1 hp.1 ha isHermitian_one,avg_one hp.2.1,mul_one]

theorem avg_r (hg : State G) (hp : State P) (hq : Q.IsHermitian) :
    avg (G ⊗ₖ P) (right α Q) = avg P Q := by
  change avg _ ((1:Mat α) ⊗ₖ Q) = _
  rw [avg_kron hg.1 hp.1 isHermitian_one hq,avg_one hg.2.1,one_mul]

theorem Selected.product (hg : Selected H G) (hp : Selected Q P) :
    Selected (left ι H + right α Q) (G ⊗ₖ P) where
  base := (left_h _ hg.base).add (right_h _ hp.base)
  hermitian := kron_h hg.hermitian hp.hermitian
  positive := by rw [size_kron hg.hermitian hp.hermitian]; exact mul_pos hg.positive hp.positive
  equation := by rw [separated,← mul_kronecker_mul,← mul_kronecker_mul,hg.equation,hp.equation]

theorem selected_exp [Nonempty α] (ha : A.IsHermitian) : Selected A (exp A) :=
  ⟨ha,ha.exp,rfl,trExp_pos ha⟩

def jointBasis (U : BasisChange α) (V : BasisChange ι) : BasisChange (α × ι) :=
  ⟨U.val ⊗ₖ V.val,by
    rw [mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,conjTranspose_kronecker,
      ← mul_kronecker_mul,← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,
      mem_unitaryGroup_iff.mp U.property,mem_unitaryGroup_iff.mp V.property,one_kronecker_one]⟩

theorem kron_change (U : BasisChange α) (V : BasisChange ι) (A : Mat α) (P : Mat ι) :
    change (jointBasis U V) (A ⊗ₖ P) = change U A ⊗ₖ change V P := by
  simp only [change,jointBasis,Matrix.star_eq_conjTranspose,conjTranspose_kronecker,
    ← mul_kronecker_mul]

end Dyson.Core.FreeEnergy
