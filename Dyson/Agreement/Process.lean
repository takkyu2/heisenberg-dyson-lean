module
public import Dyson.Agreement.Record

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

open Dyson.Core

theorem view_eq (ω : Ω) (v : Vertex) (n : ℕ) :
    Heisenberg.view ω v n = OrbitLaw.view n ω v := by
  let q := OrbitLaw.zoom n
  let f := OrbitLaw.listen q ω
  have h (j : ℕ) : Heisenberg.follow (q:=q+1) f v j = Ledger.scout f v j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      erw [Heisenberg.follow.eq_2,Ledger.scout.eq_2]
      by_cases hj : j < q+1
      · erw [dite_eq_left hj,dite_eq_left hj,ih]
        rfl
      · erw [dite_eq_right hj,dite_eq_right hj]
  exact h _

theorem clocks : Clocks := by
  filter_upwards [Core.bulk] with s H
  obtain ⟨μ,⟨hu,ha,he,hb,hc⟩,-⟩ := H.clocks
  have hx : ClockLimit s μ := by
    intro F hf
    have ht : OrbitLaw.Local F := hf
    simp only [observe_eq _ _ H.warm.le]
    exact ht.sample hu H.toOrdered
  refine ⟨μ,hx,fun _ h => local_unique h hx,ha,fun d hd E hm hs =>
    he d E hs hm,OrbitLaw.motor,OrbitLaw.measurable_motor,?_,hc⟩
  simp only [view_eq]
  exact hb.and (OrbitLaw.stabilized hu H.toOrdered)

end Dyson.Agreement
