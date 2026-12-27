module
public import Dyson.Core.Process.Exist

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

def family : Set (Set Ω) :=
  {A | ∃ D : Finset Key, ∀ x y : Ω, (∀ i ∈ D, x i = y i) → (x ∈ A ↔ y ∈ A)}

theorem whole : Set.univ ∈ family := ⟨∅,fun _ _ _ => iff_of_true trivial trivial⟩

theorem pi : IsPiSystem family := by
  rintro A ⟨D,hD⟩ B ⟨E,hE⟩ _
  refine ⟨D ∪ E,fun x y he => and_congr (hD x y fun i hi => ?_) (hE x y fun i hi => ?_)⟩
  · exact he i (mem_union_left _ hi)
  exact he i (mem_union_right _ hi)

def restrictTo (D : Finset Key) (ω : Ω) : D → Bool := fun i => ω i.val

theorem description {A : Set Ω} (hA : A ∈ family) :
    ∃ D : Finset Key, ∃ T : Set (D → Bool), A = restrictTo D ⁻¹' T := by
  obtain ⟨D,hD⟩ := hA
  refine ⟨D,restrictTo D '' A,?_⟩
  ext ω
  constructor
  · exact fun h => ⟨ω,h,rfl⟩
  rintro ⟨x,hx,he⟩
  exact (hD x ω (fun i hi => congrFun he ⟨i,hi⟩)).mp hx

theorem measurable {A : Set Ω} (hA : A ∈ family) : MeasurableSet A := by
  obtain ⟨D,T,rfl⟩ := description hA
  have hc : Continuous (restrictTo D) := continuous_pi fun i => continuous_apply i.val
  exact hc.measurable (MeasurableSet.of_discrete (s:=T))

theorem generates : (inferInstance : MeasurableSpace Ω) = MeasurableSpace.generateFrom family := by
  apply le_antisymm _ (MeasurableSpace.generateFrom_le fun _ h => measurable h)
  refine iSup_le fun i => ?_
  rintro _ ⟨A,hA,rfl⟩
  apply MeasurableSpace.GenerateMeasurable.basic
  exact ⟨{i},fun x y h => by simp [h i (mem_singleton_self i)]⟩

theorem local_indicator {A : Set Ω} (hA : A ∈ family) :
    ∃ (D : Finset Key) (F : (D → Bool) → ℝ), (∀ u, |F u| ≤ 1) ∧
      A.indicator (1 : Ω → ℝ) = ask (fun i : D => i.val.1) (fun i => i.val.2) F := by
  obtain ⟨D,T,rfl⟩ := description hA
  refine ⟨D,T.indicator 1,fun u => ?_,?_⟩
  · by_cases hu : u ∈ T <;> simp [hu]
  funext ω
  change _ = T.indicator (1 : (D → Bool) → ℝ) (restrictTo D ω)
  by_cases hu : restrictTo D ω ∈ T <;> simp [Set.indicator,hu]

theorem agree {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (ha : ∀ A ∈ family, P.real A = Q.real A) : P = Q := by
  refine Measure.ext_of_generateFrom_of_iUnion family (fun _ => Set.univ) generates pi
    (by ext; simp) (fun _ => whole) (fun _ => measure_ne_top _ _) (fun A hA => ?_)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (ha A hA)

theorem unique (hμ : Realizes s μ) (hν : Realizes s ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply agree
  intro A hA
  obtain ⟨D,F,_,he⟩ := local_indicator hA
  rw [← integral_indicator_one (measurable hA),← integral_indicator_one (measurable hA),he,
    hμ _ _ _ _ (fits _),hν _ _ _ _ (fits _)]

end Dyson.Core.Process
