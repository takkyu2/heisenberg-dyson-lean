module
public import Dyson.Core.Turns.Drain

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α}

theorem Drain.inverse (h : Drain K z) (S : Finset α) :
    (1+gate S-K)⁻¹ = G S K*skip S := by
  apply Matrix.inv_eq_right_inv
  rw [← fundamental,G,Matrix.mul_assoc,← Matrix.mul_assoc (1-T S K),
    Matrix.mul_nonsing_inv _ (h.kill S).unit,one_mul,skip_inv]

theorem Drain.symmetric (h : Drain K z) (S : Finset α) :
    R S K = gate S * (1+gate S-K)⁻¹ * gate S := by
  rw [h.inverse,Matrix.mul_assoc (gate S),Matrix.mul_assoc (G S K)]
  have ht : skip S*gate S=takeM S := by
    rw [skip,Matrix.sub_mul,one_mul,takeM,Matrix.smul_mul,gate_sq]; module
  rw [ht,R,Matrix.mul_assoc]

theorem transpose_R (h : Drain K z) (ht : Drain Kᵀ z) (S : Finset α) :
    (R S K)ᵀ = R S Kᵀ := by
  rw [h.symmetric,ht.symmetric,transpose_mul,transpose_mul,Matrix.transpose_nonsing_inv,
    transpose_sub,transpose_add,transpose_one,gate_symm,Matrix.mul_assoc]

def fee (S : Finset α) (K : M α) (f : α → ℝ) := G S K *ᵥ (skip S *ᵥ f)

theorem Drain.sum_fee (h : Drain K z) (ht : Drain Kᵀ z) (hf : ∀ i, 0 ≤ f i) (S : Finset α) :
    ∑ i, (gate S *ᵥ fee S K f) i ≤ ∑ i, f i := by
  have hp : ∀ i, 0 ≤ fee S K f i := (h.green S).pos (by
    intro i; rw [skip_mul]; split <;> linarith [hf i])
  have hh : ∑ i, ((1+gate S-K) *ᵥ fee S K f) i = ∑ i, f i := by
    rw [fee,h.solve]
  rw [sub_mulVec,add_mulVec,one_mulVec] at hh
  simp only [Pi.add_apply,Pi.sub_apply,sum_sub_distrib,sum_add_distrib] at hh
  linarith [Submarkov.sum ht.sub hp]

theorem fee_eq (h : Drain K z) (f : α → ℝ) (S : Finset α) :
    fee S K f = skip S *ᵥ f + T S K *ᵥ fee S K f := by
  have he : (1-T S K) *ᵥ fee S K f = skip S *ᵥ f := by
    rw [fee,G,mulVec_mulVec,Matrix.mul_nonsing_inv _ (h.kill S).unit,one_mulVec]
  rw [sub_mulVec,one_mulVec] at he
  exact sub_eq_iff_eq_add.mp he

end Dyson.Core.Turns
