module
public import Dyson.Core.Process.Cylinders

@[expose] public section
noncomputable section
namespace Dyson.Core.Process
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L j n k m q : ℕ} [NeZero L] [NeZero k] [NeZero q]
variable {s h t : ℝ} {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {b : ι → Tick} {μ ν : ProbabilityMeasure Ω} {F : (ι → Bool) → ℝ}

def shift (v : Point) (ω : Ω) (i : Key) := ω ((v+i.1.1,i.1.2), i.2)

theorem shift_cont (v : Point) : Continuous (shift v) :=
  continuous_pi fun _ => continuous_apply _

@[simp] theorem shift_zero (ω : Ω) : shift 0 ω = ω := by
  funext i;simp [shift]

theorem shift_add (u v : Point) (ω : Ω) : shift u (shift v ω) = shift (v+u) ω := by
  funext i;simp [shift,add_assoc]

def move (v : Point) (w : ι → Point × Fin 3) := fun i => (v+(w i).1,(w i).2)

theorem station (hs : 0 ≤ s) (h : ℝ) (w : ι → Point × Fin 3) (v : Point)
    (G : Signals k ι → ℝ) :
    expectationAt L s h (move v w) G = expectationAt L s h w G := by
  rw [← sight_eq hs h w G (proj L v),expectationAt]
  have he : spot (0:Site L) ∘ move v w = spot (proj L v) ∘ w := by
    funext i;simp [spot,move]
  unfold sight
  rw [he]

theorem Realizes.invariant (hμ : Realizes s μ) (hs : 0 ≤ s) (w : ι → Point × Fin 3)
    (b : ι → Tick) (F : (ι → Bool) → ℝ) (v : Point) :
    ∫ ω, ask w b F (shift v ω) ∂(μ : Measure Ω) =
    ∫ ω, ask w b F ω ∂(μ : Measure Ω) := by
  change ∫ ω, ask (move v w) b F ω ∂(μ : Measure Ω) = _
  rw [hμ _ _ _ _ (fits b),hμ _ _ _ _ (fits b)]
  simp only [infinite,station hs]

theorem Realizes.preserving (hμ : Realizes s μ) (hs : 0 ≤ s) (v : Point) :
    MeasurePreserving (shift v) (μ : Measure Ω) (μ : Measure Ω) := by
  have hv := (shift_cont v).measurable
  refine ⟨hv,?_⟩
  apply agree
  intro A hA
  obtain ⟨D,F,_,he⟩ := local_indicator hA
  have hi : Measurable (A.indicator (1 : Ω → ℝ)) := measurable_const.indicator (measurable hA)
  rw [← integral_indicator_one (measurable hA),← integral_indicator_one (measurable hA),
    integral_map hv.aemeasurable hi.aestronglyMeasurable,he]
  exact hμ.invariant hs _ _ _ _

theorem indicator_integrable (μ : ProbabilityMeasure Ω) (A : Set Ω) (hA : A ∈ family) :
    Integrable (A.indicator (1 : Ω → ℝ)) (μ : Measure Ω) :=
  (integrable_const (1:ℝ)).indicator (measurable hA)

end Dyson.Core.Process
