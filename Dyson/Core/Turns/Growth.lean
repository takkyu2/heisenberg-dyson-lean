module
public import Dyson.Core.Turns.Control

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α}

theorem clear_G (h : Clear K) (hp : Sum (T S K) (G S K)) :
    Clear (G S K) := by
  intro i j
  exact ge_of_tendsto' (hp i j).tendsto_sum_nat
    (fun _ => sum_nonneg fun m _ => (h.T S).pow m i j)

theorem clear_R (h : Clear (G S K)) : Clear (R S K) := by
  intro i j
  rw [R_apply]; split; exact div_nonneg (h _ _) (by norm_num); exact le_rfl

def extend (S : Finset α) (K : M α) (f : α → ℝ) :=
  G S K *ᵥ (takeM S *ᵥ f)

theorem extend_pos (h : Clear (G S K)) (hf : ∀ i, 0 ≤ f i) (i : α) :
    0 ≤ extend S K f i := by
  apply h.pos
  intro j
  simp only [takeM,smul_mulVec,Pi.smul_apply,smul_eq_mul,gate_mul]
  split; exact mul_nonneg (by norm_num) (hf _); simp

theorem gate_extend (S : Finset α) (K : M α) (f : α → ℝ) :
    gate S *ᵥ extend S K f = R S K *ᵥ f := by
  rw [R,extend,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem extend_eq (hu : IsUnit (1-T S K).det) (f : α → ℝ) :
    (1+gate S-K) *ᵥ extend S K f = gate S *ᵥ f := by
  rw [← fundamental,extend,G,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (1-T S K) _,
    Matrix.mul_nonsing_inv _ hu,one_mulVec,Matrix.mulVec_mulVec,gate_take]

theorem gate_pair (S : Finset α) (f g : α → ℝ) :
    f ⬝ᵥ (gate S *ᵥ g) = (gate S *ᵥ f) ⬝ᵥ g := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,gate_symm]

theorem Control.step (h : Control S H a b) (hf : ∀ i, 0 ≤ f i) :
    norm2 (R S H *ᵥ f) ≤ exp (4*b)*norm2 f := by
  have he := h.lower _ (extend_pos (clear_G h.clear h.series.2) hf)
  rw [extend_eq h.series.1,gate_pair,gate_extend] at he
  let g := R S H *ᵥ f
  have hn : (1-2*b)*norm2 g ≤ norm2 f := by
    have ht := norm2_pos (g-f)
    rw [norm2,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm f g] at ht
    change (1-2*b)*norm2 (R S H *ᵥ f) ≤ _
    unfold g at ht
    unfold norm2 at he ⊢
    linarith [show 0 ≤ a*(extend S H f ⬝ᵥ extend S H f) from mul_nonneg h.cost.le (norm2_pos (extend S H f))]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (4*b)) (norm2_pos f))
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*b+1 by linarith [h.lost]))
  change norm2 g ≤ _
  nlinarith [mul_nonneg (mul_nonneg h.lost (show 0 ≤ 1-4*b by linarith [h.cap])) (norm2_pos g)]

theorem Control.trace (h : Control S H a b) (n : ℕ) (hn : 4*b*n ≤ 1) :
    Matrix.trace (R S H ^ n) ≤ exp 1 * Fintype.card α := by
  have hs := clear_R (clear_G h.clear h.series.2)
  have hh (i : α) : (R S H ^ n) i i ≤ exp 1 := by
    let f : α → ℝ := (1:M α).col i
    have he (l : ℕ) : norm2 ((R S H ^ l) *ᵥ f) ≤ exp (4*b*l) := by
      induction l with
      | zero => simp [norm2,dotProduct,f,Matrix.one_apply]
      | succ l ih =>
        rw [pow_succ',← Matrix.mulVec_mulVec,Nat.cast_succ,mul_add,mul_one,add_comm,exp_add]
        exact (h.step ((hs.pow l).pos (f:=f) (fun j => Clear.one j i))).trans
          (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
    have ht := (diag_sq _ i).trans (he n)
    have hf : ((R S H ^ n) *ᵥ f) i = (R S H ^ n) i i := by
      change (R S H ^ n*(1:M α)) i i = _; rw [mul_one]
    rw [hf] at ht
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq (exp _),← exp_add]
    exact ht.trans (exp_le_exp.mpr (by linarith))
  simpa [Matrix.trace,mul_comm] using (sum_le_sum (s := univ) fun i _ => hh i)

end Dyson.Core.Turns
