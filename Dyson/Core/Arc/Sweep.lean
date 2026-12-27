module
public import Dyson.Core.Arc.Jet
public import Dyson.Core.Arc.Coin
public import Dyson.Core.Dilute.Rows

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Sweeps Dilute
open scoped Matrix.Norms.Operator

namespace Experiment
variable {t : Trial α Ω} {u : Trial α Ψ}

def mat (a : Experiment t) := ∑ r, t.wt r • liftM (a.path r)

theorem mat_join (a : Experiment t) (b : Experiment u) : (a.join b).mat = a.mat * b.mat := by
  simp only [mat,Fintype.sum_prod_type,join,joinPath,Trial.seq,Trial.joint,liftM_follow,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [sum_comm]
  simp only [mul_comm (t.wt _) (u.wt _)]

theorem mat_start (α : Type) [Fintype α] [DecidableEq α] : (start α).mat = 1 := by
  change (∑ _ : Unit, (1:ℝ) • liftM (idle α)) = _
  simp

theorem mat_coin (hL : 3 ≤ L) (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (coinGate hL e hp).mat = 1 + p • (liftM (bond e) - 1) := by
  change (∑ r, chance p r • liftM (fire e r)) = _
  simp [chance,fire,sub_smul,smul_sub]; abel

end Experiment

def tour (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (l : List (Edge L)) → Experiment (Batch.run hp l).trial
  | [] => start _
  | e::l => (coinGate hL e hp).join (tour hL hp l)

def schedule (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (n : ℕ) → Experiment (many L hp n).trial
  | 0 => start _
  | n+1 => (schedule hL hp n).join (tour hL hp (sweep L))

def pulseM (e : Edge L) := liftM (bond e)

theorem mat_tour (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    (tour hL hp l).mat = orderedStep pulseM 1 p l := by
  induction l with
  | nil => exact Experiment.mat_start _
  | cons e l ih =>
    rw [tour]
    refine (Experiment.mat_join (coinGate hL e hp) (tour hL hp l)).trans ?_
    rw [Experiment.mat_coin,ih,orderedStep,one_mul]; rfl

theorem mat_schedule (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (schedule hL hp n).mat = (orderedStep pulseM 1 p (sweep L))^n := by
  induction n with
  | zero => rw [pow_zero]; exact Experiment.mat_start _
  | succ n ih =>
    rw [schedule]
    refine (Experiment.mat_join (schedule hL hp n) (tour hL hp (sweep L))).trans ?_
    rw [mat_tour,ih,pow_succ]

def evolution (L : ℕ) [NeZero L] (s : ℝ) :=
  NormedSpace.exp (s • generator (pulseM (L := L)))

theorem mat_limit {u : ℕ} (hs : Bracket s u) :
    Tendsto (fun j => orderedStep pulseM 1 (dt s u j) (sweep L) ^ slices u j) atTop
      (𝓝 (evolution L s)) := by
  refine mesh_product (f := fun p => orderedStep _ 1 p (sweep L)) (step_zero _ _ _) ?_
    hs.dt_ne (full_duration s u)
  simpa [generator,sweep] using! step_deriv (pulseM (L := L)) 1 (sweep L)

end Dyson.Core.Arc
