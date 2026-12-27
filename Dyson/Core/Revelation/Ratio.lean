module
public import Dyson.Core.Revelation.Exchange

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {t : Trial α Ω} {a : Experiment t} (A : Tilt a) {u y : ℝ}

theorem smooth_ratio (z : ℝ) (B : Finset α) (r : Ω) : ContDiff ℝ 2 (ratio A z B r) :=
  (smooth_factor _ _ _ _).div_const _

theorem smooth_unitCost (z : ℝ) (B : Finset α) (r : Ω) (x : ℝ) :
    ContDiff ℝ 2 (unitCost A z B r x) :=
  ((contDiff_id.mul contDiff_const).exp).mul (smooth_ratio _ _ _ _)

theorem exp_rate (x : ℝ) :
    deriv (fun y => Real.exp (y*x)) = fun y => Real.exp (y*x)*x := by
  funext y; simpa using (((hasDerivAt_id' y).mul_const x).exp.deriv)

theorem exp_two (x : ℝ) :
    iteratedDeriv 2 (fun y => Real.exp (y*x)) 0 = x^2 := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,exp_rate]
  simpa [sq] using ((((hasDerivAt_id' (0:ℝ)).mul_const x).exp.mul_const x).deriv)

def compensator (g : ℝ → ℝ) := 2*(deriv g 0)^2 - iteratedDeriv 2 g 0

theorem square (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (h₀ : g 0 = 1) (x : ℝ) :
    (-2*x)^2 ≤ 8*(iteratedDeriv 2 (fun y => Real.exp (y*x)*g y) 0 + compensator g) := by
  have he : ContDiff ℝ 2 (fun y => Real.exp (y*x)) := by fun_prop
  rw [iteratedDeriv_fun_mul (by simpa using he.contDiffAt (x:=0)) (by simpa using hg.contDiffAt (x:=0))]
  norm_num [sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,exp_rate,exp_two,h₀,compensator]
  nlinarith [sq_nonneg (x+2*deriv g 0)]

def closedCost (A : Tilt a) (z : ℝ) : Data α Ω :=
  fun r B _ => compensator (ratio A z B (t.view B r))

def paid (A : Tilt a) (z : ℝ) : Data α Ω := fun r B D =>
  iteratedDeriv 2 (fun y => shifted A z y r B D) 0

theorem pay (hz : z ∈ Set.Ico (0:ℝ) 1) (r : Ω) (B D : Finset α) (hD : D ∈ inside (a.path r) B) :
    chargeF a r B D ^ 2 ≤ 8 * (paid A z r B D + closedCost A z r B D) := by
  rw [chargeF,shift_diff hD]
  exact square (ratio A z B (t.view B r)) (smooth_ratio _ _ _ _)
    (div_self (factor_zero _ hz _ _)) _

end Dyson.Core.Revelation
