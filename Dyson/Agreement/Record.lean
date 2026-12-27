module
public import Dyson.Agreement.Paths

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

open Dyson.Core

theorem read_eq {q : ℕ} (u : Room L q) : Heisenberg.read u = Process.code u := by
  funext a
  unfold Heisenberg.read Process.code Boundary.spot
  simp only [zero_add]
  rfl

theorem colors_eq (p : Equiv.Perm (Heisenberg.Site L)) : colors p = Layer.phase 0 p := by
  simp only [colors,Layer.phase,PortsMix.Z,PortsMix.pay,neg_zero,Real.exp_zero,Finset.prod_const_one]

theorem observe_eq (L q : ℕ) [NeZero L] (hs : 0 ≤ s) (F : Ω → ℝ) :
    observe L q s F = Layer.clock s 0 (fun u : Layer.Room L q => F (Process.code u)) := by
  rw [Layer.clock,HalfPlane.pinZ_field hs,Core.fieldZ_zero hs]
  simp only [neg_zero,zero_mul,zero_div,Real.exp_zero,one_mul,observe,colors_eq,norm_eq,read_eq]
  rfl

theorem local_unique {μ ν : ProbabilityMeasure Ω} (hu : ClockLimit s μ) (hv : ClockLimit s ν) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Process.agree
  intro A hA
  rw [← integral_indicator_one (Process.measurable hA),← integral_indicator_one (Process.measurable hA)]
  have ht : OrbitLaw.Local (A.indicator (1 : Ω → ℝ)) := by
    obtain ⟨D,hD⟩ := hA
    exact ⟨D,fun x y h => by simp [Set.indicator,hD x y h]⟩
  exact tendsto_nhds_unique (hu _ ht) (hv _ ht)

end Dyson.Agreement
