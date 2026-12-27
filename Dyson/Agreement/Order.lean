module
public import Dyson.Agreement.Radius
public import Dyson.Agreement.Boxes

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

theorem long_mass (hs : Core.Bulk s) : LongMass s := by
  intro ε he
  constructor
  · obtain ⟨C,hC,c,hc,ht⟩ := hs.lower ε he
    refine ⟨C,hC,c,hc,?_⟩
    filter_upwards [ht] with j hj r hr
    rw [funext (law_eq (L:=side j) s)]
    simp only [long_eq]
    exact hj r hr
  · obtain ⟨c,hc,q,hq,ht⟩ := hs.upper ε he
    refine ⟨c,hc,q,hq,?_⟩
    filter_upwards [ht] with j hj r hr
    rw [funext (law_eq (L:=side j) s)]
    simp only [long_eq]
    exact hj r hr

theorem order : Order := by
  refine ⟨Core.pressure_limit,fun _ hs => Core.m_derivative hs,hermitian,?_⟩
  filter_upwards [Core.bulk] with s hs
  refine ⟨hs.ferro,boxes hs,long_mass hs,?_⟩
  simp only [radius_eq]
  exact hs.sharp

end Dyson.Agreement
