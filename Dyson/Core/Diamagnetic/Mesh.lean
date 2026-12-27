module
public import Dyson.Core.Arc.Sweep
public import Dyson.Core.Diamagnetic.Torus

@[expose] public section
noncomputable section
namespace Dyson.Core.Diamagnetic
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Curvature
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι E : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {P Q A B H F : Mat ι} {a : Lift α}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J u v : ℝ}

open Arc Exposure Sweeps HalfPlane Dilute
open scoped Matrix.Norms.Operator

def reflect (u : ℝ) (a : Lift α) := (transport u a)ᵀ

@[simp] theorem rev_idle (u : ℝ) (α : Type) [Fintype α] [DecidableEq α] :
    reflect u (idle α) = 1 := by simp [reflect]

theorem rev_follow (a b : Lift α) :
    reflect u (Dyson.Core.follow a b) = reflect u a * reflect u b := by
  rw [reflect,transport_follow,transpose_mul]; rfl

end Dyson.Core.Diamagnetic
namespace Dyson.Core.Arc.Experiment
open Finset Matrix Dyson.Core.Diamagnetic Exposure
open scoped Classical
variable {α Ω Ψ : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ]
variable {L : ℕ} [NeZero L] {u p : ℝ}
variable {t : Trial α Ω} {w : Trial α Ψ}

def polar (a : Experiment t) (u : ℝ) := ∑ r, t.wt r • reflect u (a.path r)

theorem polar_join (a : Experiment t) (b : Experiment w) : (a.join b).polar u = a.polar u * b.polar u := by
  simp only [polar,Fintype.sum_prod_type,join,joinPath,Trial.seq,Trial.joint,rev_follow,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [sum_comm]
  simp only [mul_comm (t.wt _) (w.wt _)]

theorem polar_start (α : Type) [Fintype α] [DecidableEq α] : (start α).polar u = 1 := by
  change (∑ _ : Unit, (1:ℝ) • reflect u (idle α)) = _
  simp

theorem polar_coin (hL : 3 ≤ L) (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (coinGate hL e hp).polar u = 1 + p • (reflect u (bond e) - 1) := by
  change (∑ r, chance p r • reflect u (fire e r)) = _
  simp [chance,fire,sub_smul,smul_sub]; abel

end Dyson.Core.Arc.Experiment
namespace Dyson.Core.Diamagnetic
open Finset Matrix Arc Exposure Sweeps HalfPlane Dilute
open scoped Classical Matrix.Norms.Operator
variable {L : ℕ} [NeZero L] {u p : ℝ}


def pulseM (u : ℝ) (e : Edge L) := reflect u (bond e)

theorem polar_tour (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    (tour hL hp l).polar u = orderedStep (pulseM u) 1 p l := by
  induction l with
  | nil => exact Experiment.polar_start _
  | cons e l ih =>
    rw [tour]
    refine (Experiment.polar_join (coinGate hL e hp) (tour hL hp l)).trans ?_
    rw [Experiment.polar_coin,ih,orderedStep,one_mul]; rfl

theorem polar_schedule (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (schedule hL hp n).polar u = (orderedStep (pulseM u) 1 p (sweep L))^n := by
  induction n with
  | zero => rw [pow_zero]; exact Experiment.polar_start _
  | succ n ih =>
    rw [schedule]
    refine (Experiment.polar_join (schedule hL hp n) (tour hL hp (sweep L))).trans ?_
    rw [polar_tour,ih,pow_succ]

end Dyson.Core.Diamagnetic
