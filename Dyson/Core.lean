module
public import Dyson.Core.Conduct.Positive
public import Dyson.Core.PairPins

/-!
# Field, concentration, stationary clocks and winding

Import this module to use the low temperature results independently of
any heat-kernel expansion, two-tag scattering calculation or numerical
certificate. All parameters on the right sides below are defined in
this layer. In particular `m` is the right pressure derivative.
-/

@[expose] public section
noncomputable section

namespace Dyson.Core
open Filter Topology MeasureTheory Dyson.Core.Geometry

def Stationary (s : ℝ) (μ : ProbabilityMeasure Process.Ω) : Prop :=
  Process.Realizes s μ ∧
  (∀ v, MeasurePreserving (Process.shift v) (μ : Measure Process.Ω) μ) ∧
  (∀ (d : ℕ) [NeZero d] (S : Set Process.Ω), Process.Stable μ d S → MeasurableSet S →
    (μ : Measure Process.Ω).real S = 0 ∨ (μ : Measure Process.Ω).real S = 1) ∧
  (∀ᵐ ω ∂(μ : Measure Process.Ω), Function.Bijective (OrbitLaw.motor ω)) ∧
  (∀ v : Point, (μ : Measure Process.Ω).real {ω | OrbitLaw.hole ω v} = 2*m s)

theorem clocks {s : ℝ} (h : FieldLaw.Ordered s) : ∃! μ, Stationary s μ := by
  obtain ⟨μ,hμ⟩ := Process.exists_law h
  exact ⟨μ,⟨hμ,hμ.preserving h.warm.le,fun _ _ _ => hμ.ergodic h,
      OrbitLaw.bijective hμ h,OrbitLaw.C8 hμ h⟩,fun _ hν => Process.unique hν.1 hμ⟩

/-- All conclusions are at each sufficiently large fixed real s.
The volume grows through all even lengths from four on. -/
structure Bulk (s : ℝ) : Prop extends FieldLaw.Ordered s where
  derivative : HasDerivWithinAt (phi s) (m s) (Set.Ioi 0) 0
  boxes : ∃ C > 0, ∃ N ≥ 4, MeasureSpin.Concentrates s C N
  clocks : ∃! μ, Stationary s μ
  axis : Polar.Longitudinal s
  highest : Tendsto (fun k => Polar.B (side k) s) atTop (𝓝 0)
  winding : ∀ β t, 0 < β → β*t = s → Limit.WindingLimit β t ∧ 0 < Limit.K β t

theorem bulk : ∀ᶠ s : ℝ in atTop, Bulk s := by
  filter_upwards [FieldLaw.late,MeasureSpin.F,Sizing.zero_axis,Conduct.winding] with s h hf ha hw
  exact ⟨h,m_derivative h.warm.le,hf,clocks h,ha.1,ha.2.1,hw⟩

end Dyson.Core
