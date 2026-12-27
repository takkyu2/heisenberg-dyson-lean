module
public import Dyson.Core.Thinning.Good

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}

def allow (D : E → Finset ι) (X : E → M α) (J : Finset ι) (e : E) :=
  if Disjoint J (D e) then X e else 0

def safe (D : E → Finset ι) (X : E → M α) (J : Finset ι) :=
  ∑ e, allow D X J e

theorem allow_good (hx : ∀ e, Good (X e)) (J : Finset ι) (e : E) :
    Good (allow D X J e) := by unfold allow; split; exact hx e; exact Good.zero
theorem safe_good (hx : ∀ e, Good (X e)) (J : Finset ι) :
    Good (safe D X J) := Good.sum fun e _ => allow_good hx J e
theorem safe_le (hx : ∀ e, Good (X e)) (J : Finset ι) :
    Below (safe D X J) (∑ e, X e) := by
  intro i j
  simp only [safe,Matrix.sum_apply]
  exact sum_le_sum fun e _ => by unfold allow; split; exact le_rfl; exact hx e i j
@[simp] theorem safe_empty (D : E → Finset ι) (X : E → M α) : safe D X ∅ = ∑ e, X e := by
  simp [safe,allow]

theorem delta_mul (D : E → Finset ι) (X : E → M α) (f : Finset ι → M α) (J : Finset ι) :
    Window.diff (fun S => safe D X S * f S) J =
    ∑ e, X e * Window.diff f (J \ D e) := by
  have he (S) : safe D X S * f S =
      ∑ e, X e * (if Disjoint S (D e) then f S else 0) := by
    rw [safe,Finset.sum_mul]
    apply sum_congr rfl
    intro e _
    by_cases h : Disjoint S (D e) <;> simp [allow,h]
  rw [Window.diff]
  simp only [he,Finset.smul_sum,← Matrix.mul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← Finset.mul_sum,← diff_free f J (D e)]
  rfl

theorem delta_good (hx : ∀ e, Good (X e)) (J : Finset ι) (k : ℕ) :
    Good (Window.diff (fun S => safe D X S ^ k) J) := by
  induction k generalizing J with
  | zero =>
    simp only [pow_zero,diff_const]
    split; exact Good.one; exact Good.zero
  | succ k ih =>
    simp only [pow_succ',delta_mul]
    exact Good.sum fun e _ => (hx e).mul (ih _)

theorem contacts_good (hx : ∀ e, Good (X e)) (hs : 0 ≤ s) (J : Finset ι) :
    Good (Window.diff (fun S => exp (s • safe D X S)) J) := by
  intro i j
  have he := hasSum_sum (s := J.powerset) (fun S _ =>
    (coeff_sum s (safe D X S) i j).mul_left ((-1:ℝ)^S.card))
  simp only [Window.diff,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← he.tsum_eq]
  refine tsum_nonneg fun n => ?_
  have hh := mul_nonneg (show 0 ≤ coeff s n by unfold coeff; positivity)
    (delta_good (D := D) hx J n i j)
  simp only [Window.diff,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum] at hh
  simpa only [mul_left_comm (coeff s n)] using hh

end Dyson.Core.Thinning
