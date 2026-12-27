module
public import Dyson.Core.Turns.Split

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


open scoped Matrix.Norms.Operator

structure Drain (K : M α) (z : ℝ) : Prop where
  clear : Clear K
  live : z ∈ Set.Ico (0:ℝ) 1
  total : ∀ i, ∑ j, K i j ≤ z

theorem Drain.sub (h : Drain K z) : Submarkov K :=
  ⟨h.clear,fun i => (h.total i).trans h.live.2.le⟩

theorem Drain.tiny (h : Drain K z) : ‖K‖ < 1 :=
  (norm_bound (fun i => by simpa [abs_of_nonneg (h.clear i _)] using h.total i) h.live.1).trans_lt h.live.2

theorem Drain.unit (h : Drain K z) : IsUnit (1-K).det := by
  have hh := summable_geometric_of_norm_lt_one h.tiny
  have he := sum_eq (K:=K) (P:=∑' n : ℕ, K^n) (fun i j => entry_sum hh.hasSum i j)
  have hy := congrArg Matrix.det he
  rw [det_mul,det_one] at hy
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hy ▸ one_ne_zero))

theorem Drain.kill (h : Drain K z) (S : Finset α) : Drain (T S K) z := by
  refine ⟨h.clear.T _,h.live,fun i => le_trans ?_ (h.total i)⟩
  exact sum_le_sum fun j _ => by rw [T_apply];split <;> linarith [h.clear i j]

theorem Drain.green (h : Drain K z) (S : Finset α) : Clear (G S K) :=
  clear_G h.clear (fun i j => entry_sum (sum_power (h.kill S).tiny (h.kill S).unit) i j)

theorem Drain.solve (h : Drain K z) (S : Finset α) (f : α → ℝ) :
    (1+gate S-K) *ᵥ (G S K *ᵥ (skip S *ᵥ f)) = f := by
  rw [← fundamental,G,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (1-T S K) _,
    Matrix.mul_nonsing_inv _ (h.kill S).unit,one_mulVec,Matrix.mulVec_mulVec,skip_inv,one_mulVec]

theorem Drain.less (h : Drain K z) (S : Finset α) (i : α) :
    ∑ j, (G S K*takeM S) i j ≤ (1+z)/2 := by
  let v := fun _ : α => (1+z)/2
  have hb : ∀ j, (takeM S *ᵥ (1 : α → ℝ)) j ≤ ((1-T S K) *ᵥ v) j := by
    intro j
    have ht : (K *ᵥ v) j ≤ z := by
      simp only [mulVec,dotProduct,v,← Finset.sum_mul]
      apply le_trans _ (h.total j)
      exact mul_le_of_le_one_right (sum_nonneg fun _ _ => h.clear _ _) (by linarith [h.live.2])
    rw [sub_mulVec,one_mulVec,T,← mulVec_mulVec,Pi.sub_apply,skip_mul,takeM,smul_mulVec,
      Pi.smul_apply,smul_eq_mul,gate_mul]
    simp only [Pi.one_apply,v] at *
    split <;> linarith [h.live.2]
  have he := (h.green S).mono hb i
  rw [mulVec_mulVec,mulVec_mulVec,G,Matrix.nonsing_inv_mul _ (h.kill S).unit,one_mulVec] at he
  simpa only [G,mulVec,dotProduct,Pi.one_apply,mul_one,v] using he

theorem Drain.renew (h : Drain K z) (S : Finset α) : Drain (R S K) ((1+z)/2) := by
  refine ⟨clear_R (h.green _),⟨by linarith [h.live.1],by linarith [h.live.2]⟩,?_⟩
  intro i
  by_cases hi : i ∈ S
  · simpa only [R,Matrix.mul_assoc,gate_left,hi,↓reduceIte] using h.less S i
  simp only [R,Matrix.mul_assoc,gate_left,hi,↓reduceIte,sum_const_zero]
  linarith [h.live.1]

end Dyson.Core.Turns
