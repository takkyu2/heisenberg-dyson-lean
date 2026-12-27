module
public import Dyson.Core.Flight.Log

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


def driftN (K X : M α) : ℕ → M α
  | 0 => 0
  | n+1 => driftN K X n * K + K^n * X

def costN (K X Y : M α) : ℕ → M α
  | 0 => 0
  | n+1 => costN K X Y n * K + (2:ℝ) • (driftN K X n * X) + K^n * Y

theorem Regular.power {A : Curve α} (h : Regular A K X Y) (n : ℕ) :
    Regular (fun y => A y ^ n) (K^n) (driftN K X n) (costN K X Y n) := by
  induction n with
  | zero => simpa [driftN,costN] using (Regular.fixed (1 : M α))
  | succ n ih => simp only [pow_succ,driftN,costN]; exact ih.mul h

theorem drift_trace (K X : M α) (n : ℕ) (B : M α) (h : Commute K B) :
    trace (driftN K X (n+1) * B) = (n+1:ℝ) * trace (K^n*X*B) := by
  induction n generalizing B with
  | zero => simp [driftN]
  | succ n ih =>
    rw [driftN,Matrix.add_mul,trace_add,Matrix.mul_assoc,ih _ ((Commute.refl _).mul_right h)]
    have ht : trace (K^n*X*(K*B)) = trace (K^(n+1)*X*B) := by
      rw [h.eq,← Matrix.mul_assoc,Matrix.trace_mul_comm _ K,← Matrix.mul_assoc,
        ← Matrix.mul_assoc,← pow_succ']
    rw [ht,Nat.cast_succ]
    ring

theorem drift_eq (K X : M α) (n : ℕ) :
    trace (driftN K X (n+1)) / (n+1:ℝ) = trace (K^n*X) := by
  rw [div_eq_iff (by positivity),mul_comm]
  simpa using drift_trace K X n 1 (Commute.one_right _)

theorem Speed.power {A : Curve α} {x : ℝ} (h : Speed A X x) (n : ℕ) :
    Speed (fun y => A y ^ n) (driftN (A x) X n) x := by
  induction n with
  | zero => simpa [driftN] using (Speed.fixed (1 : M α) x)
  | succ n ih => simp only [pow_succ,driftN]; exact ih.mul h

theorem Regular.cost_eq {A : Curve α} (h : Regular A K X Y) (n : ℕ) :
    trace (costN K X Y (n+1)) / (n+1:ℝ) = trace (driftN K X n*X + K^n*Y) := by
  have hs := (h.power (n+1)).2.2.2.trace
  have he := ((h.speed.power n).mul h.2.2.2).trace
  rw [h.1,h.2.1] at he
  apply (hs.div_const (n+1:ℝ)).unique
  apply he.congr_of_eventuallyEq
  filter_upwards [h.2.2.1] with y hy
  rw [(hy.power (n+1)).unique,drift_eq]

end Dyson.Core.Flight
