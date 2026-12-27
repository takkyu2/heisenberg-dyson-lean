module
public import Dyson.Core.Flight.Recurrence
public import Dyson.Core.Flight.Powers

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


open scoped Matrix.Norms.Operator
variable {A : Curve α}

def firstN (K X : M α) (n : ℕ) := trace (driftN K X (n+1)) / (n+1:ℝ)
def secondN (K X Y : M α) (n : ℕ) := trace (costN K X Y (n+1)) / (n+1:ℝ)

theorem sum_drift (X : M α) (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) :
    HasSum (driftN K X) ((1-K)⁻¹*X*(1-K)⁻¹) := by
  simpa [driftN] using recurrence_sum (F := driftN K X)
    (fun n => by rw [driftN]) ((sum_power hk hu).mul_right X) hk hu

theorem sum_cost (X Y : M α) (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) :
    HasSum (costN K X Y) (((2:ℝ) • ((1-K)⁻¹*X*(1-K)⁻¹*X) + (1-K)⁻¹ * Y)*(1-K)⁻¹) := by
  simpa [costN] using recurrence_sum (F := costN K X Y)
    (fun n => by rw [costN,add_assoc])
    ((((sum_drift X hk hu).mul_right X).const_smul (2:ℝ)).add
      ((sum_power hk hu).mul_right Y)) hk hu

theorem sum_first (X : M α) (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) :
    HasSum (firstN K X) (first K X) := by
  unfold firstN first
  simp_rw [drift_eq]
  rw [trace_mul_comm X]
  exact trace_sum ((sum_power hk hu).mul_right X)

theorem Regular.sum_second (h : Regular A K X Y) (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) :
    HasSum (secondN K X Y) (second K X Y) := by
  unfold secondN second
  simp_rw [h.cost_eq]
  rw [add_comm (Y*_),trace_add,trace_mul_comm Y,
    trace_mul_comm _ (1-K)⁻¹,← Matrix.mul_assoc,← Matrix.mul_assoc,← trace_add]
  exact trace_sum (((sum_drift X hk hu).mul_right X).add ((sum_power hk hu).mul_right Y))

theorem Regular.unique {B : Curve α} (h : Regular A K X Y) (k : Regular B K U W)
    (he : A = B) : X = U ∧ Y = W := by
  subst B
  exact ⟨h.2.1.symm.trans k.2.1, h.2.2.2.unique.symm.trans k.2.2.2.unique⟩

theorem Regular.split (h : Regular A K X Y) (m n : ℕ) :
    costN K X Y (m+n) = costN K X Y m * K^n + (2:ℝ) • (driftN K X m*driftN K X n) +
      K^m * costN K X Y n := by
  have hp := h.power (m+n)
  rw [pow_add] at hp
  exact (hp.unique ((h.power m).mul (h.power n)) (by ext; rw [pow_add])).2

end Dyson.Core.Flight
