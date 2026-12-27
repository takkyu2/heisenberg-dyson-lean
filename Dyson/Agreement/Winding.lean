module
public import Dyson.Agreement.Exchange
public import Dyson.Agreement.Order

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

theorem K_eq (hw : Core.Limit.WindingLimit β t) :
    K β t = Core.Limit.K β t := by
  simp only [K,winding_eq]
  exact hw.1.limUnder_eq

theorem transverse_limit (hw : Core.Limit.WindingLimit β t) (hh : h ∈ Set.Ioc (0:ℝ) 1) :
    transverse β t h = Core.Limit.transverseLimit β t h := by
  simp only [transverse,transverse_eq]
  exact (hw.2.1 h hh).limUnder_eq

theorem winding : Winding := by
  filter_upwards [Core.bulk] with s hs
  constructor
  · simp only [highest_eq _ hs.warm.le]
    exact hs.highest
  intro β t hβ _ he
  obtain ⟨hw,hp⟩ := hs.winding β t hβ he
  rw [K_eq hw]
  refine ⟨hp,?_,fun h hh => ?_,?_⟩
  · simp only [winding_eq]
    exact hw.1
  · simp only [transverse_eq,transverse_limit hw hh]
    exact hw.2.1 h hh
  · apply hw.2.2.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
      with h hh ht
    exact (transverse_limit hw ⟨hh,ht⟩).symm

end Dyson.Agreement
