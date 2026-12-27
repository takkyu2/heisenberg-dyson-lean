module
public import Dyson.Core.Spectral
public import Dyson.Core.Torus

/-! A change of one exchange term costs at most twice its coupling in
the log partition, independently of field and volume. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Matrix Quantum

namespace Quantum

variable {ι E : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem hermitian_real (d : ι → ℝ) : (rd d).IsHermitian := by
  unfold Matrix.IsHermitian rd
  ext i j
  by_cases h : i = j <;> simp [h, Ne.symm]

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian_sum [Fintype E] (f : E → Mat ι) (h : ∀ e, (f e).IsHermitian) :
    (∑ e, f e).IsHermitian := by
  unfold IsHermitian at *
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun e _ => h e)

theorem adjoint_real (s : ℝ) : IsSelfAdjoint (s:ℂ) := by simp [IsSelfAdjoint]

theorem value_add (U : BasisChange ι) (A B : Mat ι) (i : ι) :
    value U (A+B) i = value U A i + value U B i := by
  simp [value, change, mul_add, add_mul]

theorem value_smul (U : BasisChange ι) (s : ℝ) (A : Mat ι) (i : ι) :
    value U ((s:ℂ) • A) i = s * value U A i := by
  simp [value, change]

theorem value_sum_op [Fintype E] (U : BasisChange ι) (f : E → Mat ι) (i : ι) :
    value U (∑ e, f e) i = ∑ e, value U (f e) i := by
  simp only [value, change, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Complex.re_sum]

theorem value_unitary (U : BasisChange ι) {A : Mat ι} (h : A ∈ unitaryGroup ι ℂ) (i : ι) :
    |value U A i| ≤ 1 := by
  let V : BasisChange ι := ⟨A,h⟩
  exact (Complex.abs_re_le_norm _).trans (weight_le (U * V * U⁻¹) i i)

end Quantum

variable {α E : Type} [Fintype α] [DecidableEq α] [Fintype E]

def swapSpin (x y : α) (σ : Spin α) : Spin α := σ ∘ Equiv.swap x y
def pair (x y : α) : Op α := Matrix.of fun σ τ => if σ = swapSpin x y τ then 1 else 0

omit [Fintype α] in
@[simp] theorem swapSpin_twice (x y : α) (σ : Spin α) :
    swapSpin x y (swapSpin x y σ) = σ := by
  funext i; simp [swapSpin]

theorem pair_hermitian (x y : α) : (pair x y).IsHermitian := by
  unfold IsHermitian
  ext σ τ
  have h : τ = swapSpin x y σ ↔ σ = swapSpin x y τ := by
    constructor <;> intro he <;> rw [he, swapSpin_twice]
  simp [pair, h]

theorem pair_unitary (x y : α) : pair x y ∈ unitaryGroup (Spin α) ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pair_hermitian x y).eq]
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [pair, Matrix.of_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq',
    swapSpin_twice]

def exponentOp (l r : E → α) (s h : ℝ) : Op α :=
  (h:ℂ) • Mz α + (s:ℂ) • ∑ e, pair (l e) (r e)

theorem exponentOp_hermitian (l r : E → α) (s h : ℝ) :
    (exponentOp l r s h).IsHermitian :=
  ((hermitian_real (mag (α := α))).smul (adjoint_real h)).add
    ((hermitian_sum _ (fun e => pair_hermitian (l e) (r e))).smul (adjoint_real s))

theorem exponentOp_change (l r l' r' : E → α) (s h : ℝ) (bad : E → Prop)
    [DecidablePred bad] (he : ∀ e, ¬bad e → l e = l' e ∧ r e = r' e) :
    |logZ (exponentOp l r s h) - logZ (exponentOp l' r' s h)| ≤
      2 * |s| * (Finset.univ.filter bad).card := by
  apply logZ_diff (exponentOp_hermitian _ _ _ _) (exponentOp_hermitian _ _ _ _)
  intro U i
  simp only [exponentOp, value_add, value_smul, value_sum_op, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  rw [mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← Finset.sum_boole (R := ℝ), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hb : bad e
  · rw [ite_eq_left hb, mul_one]
    exact (abs_sub _ _).trans (by
      linarith [value_unitary U (pair_unitary (l e) (r e)) i,
        value_unitary U (pair_unitary (l' e) (r' e)) i])
  · simp [hb, (he e hb).1, (he e hb).2]

variable (L : ℕ) [NeZero L]

def torusOp (s h : ℝ) := exponentOp (fun e : Edge L => e.1) tip s h

theorem torusOp_hermitian (s h : ℝ) : (torusOp L s h).IsHermitian :=
  exponentOp_hermitian _ _ _ _

theorem pair_bond (e : Edge L) : pair e.1 (tip e) = transport 0 (bond e) := by
  ext σ τ
  simp only [pair, Matrix.of_apply, transport_apply, zero_mul, Complex.exp_zero]
  rfl

theorem torusOp_eq (β t h : ℝ) : torusOp L (β*t) h =
    (h:ℂ) • Mz (Site L) + (-(β:ℂ)) • hamiltonian bond t 0 := by
  simp only [torusOp, exponentOp, pair_bond, hamiltonian, exchange, smul_smul,
    neg_mul_neg, Complex.ofReal_mul]

theorem trExp_torus (β t h : ℝ) :
    (trExp (torusOp L (β*t) h) : ℂ) = torusZ L β t h 0 := by
  rw [trExp_trace (torusOp_hermitian L _ _), torusOp_eq, torusZ, field_partition]
  simp [twist]

end Dyson.Core
