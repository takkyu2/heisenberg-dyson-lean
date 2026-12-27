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


def top (a b c : ℝ) := c + b^2/(1-a)

theorem top_test (ha : a < 1) (b c t : ℝ) :
    par a b c t ≤ t^2 + top a b c := by
  have hp : 0 < 1-a := by linarith
  unfold par top
  field_simp
  nlinarith [sq_nonneg (b - t*(1-a))]

theorem top_witness (ha : a < 1) (b c : ℝ) :
    ∃ t, par a b c t = t^2 + top a b c := by
  have hp : 0 < 1-a := by linarith
  refine ⟨b/(1-a),?_⟩
  unfold par top
  field_simp;ring

theorem close (hp : ∀ i, ∑ j, K i j < 1) (h : ∀ e : ℝ, 0 ≤ e →
    Expense K X Y (fun i => f i+e) → Expense K X Y (fun i => f i+z*e))
    (hz : z < 1) : Expense K X Y f := by
  let D (i : α) := top (∑ j, K i j) (∑ j, X i j) (∑ j, Y i j) - f i
  have he (i : α) (t : ℝ) :
      (∑ j, par (K i j) (X i j) (Y i j) t) ≤ t^2+(f i+D i) := by
    simp only [D,par,sum_add_distrib,← Finset.mul_sum,add_sub_cancel]
    simpa only [par] using top_test (hp i) (∑ j, X i j) (∑ j, Y i j) t
  intro i t
  obtain ⟨j,_,hj⟩ := exists_max_image univ D ⟨i,mem_univ _⟩
  have hm : D j ≤ 0 := by
    by_contra! hn
    have hh := h (D j) hn.le (by
      intro k u
      exact (he k u).trans (add_le_add le_rfl (add_le_add le_rfl (hj k (mem_univ k)))))
    obtain ⟨v,hv⟩ := top_witness (hp j) (∑ l, X j l) (∑ l, Y j l)
    have hh' := hh j v
    simp only [par,sum_add_distrib,← Finset.mul_sum] at hh' hv
    have hk := mul_lt_of_lt_one_left hn hz
    unfold D at *
    linarith
  linarith [he i t,hj i (mem_univ _)]

theorem composition (h : Expense P U W g) (hp : Submarkov P) (ha : Moments K X Y) (i : α)
    (t : ℝ) :
    ∑ j, par ((K*P) i j) ((X*P+K*U) i j) ((Y*P+(2:ℝ) • (X*U)+K*W) i j) t ≤
    (∑ j, par (K i j) (X i j) (Y i j) t) + (K *ᵥ g) i := by
  have hs := sum_le_sum (s := univ) fun j _ => h.compose hp (ha i j) t j
  rw [sum_comm,sum_add_distrib] at hs
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.mulVec,
    dotProduct,par,sum_add_distrib,← Finset.mul_sum,mul_assoc] at hs ⊢
  exact hs

end Dyson.Core.Turns
