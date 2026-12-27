module
public import Dyson.Core.Process.Atomic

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

abbrev binCount (t : Tick) := t.1+1
instance (t : Tick) : NeZero (binCount t) := ⟨by simp [binCount]⟩

def mesh (b : ι → Tick) := ∏ i, binCount (b i)
instance (b : ι → Tick) : NeZero (mesh b) := by
  constructor
  unfold mesh
  exact prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _

def Fits (b : ι → Tick) (q : ℕ) := ∀ i, binCount (b i) ∣ q
theorem fits (b : ι → Tick) : Fits b (mesh b) :=
  fun i => dvd_prod_of_mem _ (mem_univ i)

def decoder (b : ι → Tick) (F : (ι → Bool) → ℝ) (u : Signals q ι) :=
  F (fun i => decide (((b i).2,i) ∈ combine (binCount (b i)) u))

def ask (w : ι → Point × Fin 3) (b : ι → Tick) (F : (ι → Bool) → ℝ) (ω : Ω) :=
  F (fun i => ω (w i,b i))

theorem ask_cont (w : ι → Point × Fin 3) (b : ι → Tick) (F : (ι → Bool) → ℝ) :
    Continuous (ask w b F) :=
  (continuous_of_discreteTopology (f:=F)).comp
    (continuous_pi fun i => continuous_apply (w i,b i))

def code (u : Room L n) (z : Key) : Bool :=
  decide ((z.2.2, spot (0:Site L) z.1) ∈ combine (binCount z.2) u.2)

theorem reveal (hq : Fits b q) (hn : q ∣ n) (u : Room L n)
    (w : ι → Point × Fin 3) (F : (ι → Bool) → ℝ) :
    ask w b F (code u) =
      sight w (decoder (q:=q) b F) 0 (combine q u.2) := by
  unfold ask code sight decoder
  congr 1
  funext i
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,combine_pull,pull_mem,combine_comp (hq i) hn]; rfl

theorem grid_integral (hs : 0 ≤ s) (h : ℝ) (hq : Fits b q) (hn : q ∣ n)
    [NeZero n] (w : ι → Point × Fin 3) (F : (ι → Bool) → ℝ) :
    ∫ ω, ask w b F ω ∂(push hs h (code (L:=L) (n:=n)) : Measure Ω) =
      expectationAt L s h w (decoder (q:=q) b F) := by
  rw [integral_push,expectationAt,← coarse hs h _ hn]
  simp_rw [reveal hq hn]
  rfl

def Realizes (s : ℝ) (μ : ProbabilityMeasure Ω) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Point × Fin 3)
    (b : ι → Tick) (F : (ι → Bool) → ℝ) (q : ℕ) [NeZero q], Fits b q →
      ∫ ω, ask w b F ω ∂(μ : Measure Ω) = infinite s w (decoder (q:=q) b F)

end Dyson.Core.Process
