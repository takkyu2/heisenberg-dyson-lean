module
public import Dyson.Core.Process.Consistent

@[expose] public section
noncomputable section
namespace Dyson.Core.Process
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L j n k m q : ℕ} [NeZero L] [NeZero k] [NeZero q]
variable {s h t : ℝ} {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}

open scoped ENNReal
variable {E : Type} [MeasurableSpace E]

def atoms (p : α → ℝ) (f : α → E) := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (f i)

theorem total {p : α → ℝ} (hp : Laplace.Weights p) (f : α → E) : IsProbabilityMeasure (atoms p f) := by
  constructor
  rw [atoms,sum_apply]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.nonneg i),hp.total,ENNReal.ofReal_one]

theorem formula [MeasurableSingletonClass E] {p : α → ℝ} (hp : Laplace.Weights p)
    (f : α → E) (G : E → ℝ) :
    ∫ x, G x ∂(atoms p f) = ∑ i, p i * G (f i) := by
  unfold atoms
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp.nonneg i),smul_eq_mul]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

def push (hs : 0 ≤ s) (h : ℝ) (f : Room L k → E) : ProbabilityMeasure E :=
  ⟨atoms (chance s h) f,total (weights hs h) f⟩

theorem integral_push [MeasurableSingletonClass E] (hs : 0 ≤ s) (h : ℝ)
    (f : Room L k → E) (G : E → ℝ) :
    ∫ x, G x ∂(push hs h f : Measure E) = clock s h (fun i => G (f i)) := by
  rw [clock_sum]
  exact formula (weights hs h) f G

abbrev Tick := Σ a : ℕ, Fin (a+1)
abbrev Key := (Point × Fin 3) × Tick
abbrev Ω := Key → Bool


end Dyson.Core.Process
