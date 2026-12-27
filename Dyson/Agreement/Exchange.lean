module
public import Dyson.Agreement.Operators

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

theorem exchange : Exchange := by
  intro L _ hL β t hβ ht
  have hs := mul_nonneg hβ.le ht.le
  refine ⟨(unbroken L t).1,(unbroken L t).2,exponent_eq L β t,
    Core.prior_sum hs,?_,?_,?_,?_,?_,?_⟩
  · rw [funext (law_eq (L:=L) (β*t))]
    exact Core.law_total (Core.bond (L:=L)) hs
  · rw [norm_eq,H_eq]
    exact Core.normalizer_gibbs _ β t hs
  · intro h θ
    rw [show path (L:=L) = fun j w => encode (Core.path j w) from
      funext fun j => funext (ordered j)]
    exact Core.torus_cycles hL β t h θ
  · rw [winding_eq,longitudinal_eq]
    exact Core.Rz_zero L hL β t hs
  · rw [winding_eq,transverse_eq]
    exact Core.Ry_zero L hL β t hs
  · rw [funext (run_eq (L:=L)),winding_eq]
    simp only [law_eq]
    exact Core.A_expectation L hL β t hβ ht.le

end Dyson.Agreement
