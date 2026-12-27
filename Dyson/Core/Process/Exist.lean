module
public import Dyson.Core.Process.Test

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

theorem continuous_mean (F : Ω → ℝ) (hf : Continuous F) :
    Continuous (fun μ : ProbabilityMeasure Ω => ∫ ω, F ω ∂(μ : Measure Ω)) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨F,hf⟩ : C(Ω,ℝ))

def gridLaw (hs : 0 ≤ s) (n : ℕ) : ProbabilityMeasure Ω :=
  letI : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  push hs 0 (code (L:=side n) (n:=n.factorial))

theorem moments (H : Ordered s) (w : ι → Point × Fin 3) (b : ι → Tick)
    (F : (ι → Bool) → ℝ) (hq : Fits b q) :
    Tendsto (fun n => ∫ ω, ask w b F ω ∂(gridLaw H.warm.le n : Measure Ω))
      atTop (𝓝 (infinite s w (decoder (q:=q) b F))) := by
  apply (H.zero w (decoder (q:=q) b F)).congr'
  filter_upwards [eventually_ge_atTop q] with n hn
  have : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  exact (grid_integral H.warm.le 0 hq (Nat.dvd_factorial (NeZero.pos q) hn) w F).symm

theorem exists_law (H : Ordered s) : ∃ μ, Realizes s μ := by
  obtain ⟨μ,_,j,hj,hc⟩ := isCompact_univ.tendsto_subseq
    (x:=gridLaw H.warm.le) (fun _ => Set.mem_univ _)
  refine ⟨μ,?_⟩
  intro ι _ _ w b F q _ hq
  exact tendsto_nhds_unique
    (((continuous_mean _ (ask_cont w b F)).tendsto _).comp hc)
    ((moments H w b F hq).comp hj.tendsto_atTop)

def law (s : ℝ) (H : Ordered s) : ProbabilityMeasure Ω := (exists_law H).choose

theorem realized (H : Ordered s) : Realizes s (law s H) := (exists_law H).choose_spec

end Dyson.Core.Process
