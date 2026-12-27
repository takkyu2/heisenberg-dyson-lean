module
public import Dyson.Core.Symmetric.Rep
public import Dyson.Core.Symmetric.Count

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]

variable {G : Op α}
def sym (P : Finset α) : Op α :=
  (Fintype.card (Local P):ℝ)⁻¹ • ∑ f : Local P, rep f.val

theorem sym_h (P : Finset α) : (sym P).IsHermitian := by
  change star _ = _
  rw [sym,star_smul,star_trivial,star_sum]
  simp only [← rep_inv]
  exact congrArg (fun Q : Op α => (Fintype.card (Local P):ℝ)⁻¹ • Q)
    (Equiv.sum_comp (Equiv.inv (Local P)) (fun i => rep i.val))

theorem right_sym (f : Local P) : rep f.val * sym P = sym P := by
  rw [sym,Matrix.mul_smul,Finset.mul_sum]
  simp only [← rep_mul]
  exact congrArg (fun Q : Op α => (Fintype.card (Local P):ℝ)⁻¹ • Q)
    (Equiv.sum_comp (Equiv.mulLeft f) (fun i => rep i.val))

theorem sym_idem (P : Finset α) : sym P * sym P = sym P := by
  conv_lhs => lhs; rw [sym]
  rw [Matrix.smul_mul,Finset.sum_mul]
  simp only [right_sym,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : (Fintype.card (Local P):ℝ) ≠ 0)]

def up (P : Finset α) (σ : Spin α) : ℝ := if Disjoint P (down σ) then 1 else 0
def allUp (P : Finset α) := rd (up P)

theorem up_idem (P : Finset α) : allUp P * allUp P = allUp P := by
  rw [allUp,rd,Matrix.diagonal_mul_diagonal]
  congr 1; funext i; simp [up]; split <;> norm_num

theorem accepts (f : Local P) : rep f.val * allUp P = allUp P := by
  ext σ τ
  rw [allUp,rd,Matrix.mul_diagonal,Matrix.diagonal_apply,rep_apply,up]
  by_cases h : Disjoint P (down τ)
  · have he : paint (plain f.val) τ = τ := by
      have hu (i : α) (hi : i ∈ P) : τ i = true := by
        simpa [down] using (Finset.disjoint_left.mp h hi : i ∉ down τ)
      funext i
      change τ ((f⁻¹).val i) = τ i
      by_cases hi : i ∈ P
      · rw [hu i hi,hu _ ((belongs f⁻¹ i).mpr hi)]
      · rw [outside _ hi]
    by_cases e : σ = τ <;> simp [he,e,up,h]
  · by_cases e : σ = τ <;> simp [e,up,h]

theorem sym_accepts (P : Finset α) : sym P * allUp P = allUp P := by
  rw [sym,Matrix.smul_mul,Finset.sum_mul]
  simp only [accepts,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : (Fintype.card (Local P):ℝ) ≠ 0)]

theorem projection (hg : State G) (P : Finset α) :
    avg G (allUp P) ≤ avg G (sym P) ∧ avg G (sym P) ≤ 1 := by
  have hu : (allUp P).IsHermitian := hermitian_real _
  have he := congrArg Matrix.conjTranspose (sym_accepts P)
  rw [conjTranspose_mul,hu.eq,(sym_h P).eq] at he
  constructor
  · have hx := hg.square ((sym_h P).sub hu)
    rw [sq,sub_mul,mul_sub,mul_sub,sym_idem,sym_accepts,up_idem,he,sub_self,
      sub_zero,map_sub] at hx
    exact sub_nonneg.mp hx
  · have hx := hg.square (isHermitian_one.sub (sym_h P))
    rw [sq,sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,sym_idem,sub_self,
      sub_zero,map_sub,avg_one hg.2.1] at hx
    exact sub_nonneg.mp hx

theorem trace_sym (π : Equiv.Perm α) (P : Finset α) :
    (trace (sym P * rep π)).re = (P.card+1:ℝ)*HalfPlane.factor π P := by
  simp only [sym,Matrix.smul_mul,Finset.sum_mul,← rep_mul,trace_smul,trace_sum,rep_trace,
    Complex.smul_re,smul_eq_mul,Complex.re_sum,Complex.ofReal_re,uniform_sum]
  have hc : 0 < (Fintype.card (Local P):ℝ) := by positivity
  field_simp

end Dyson.Core.Symmetric
