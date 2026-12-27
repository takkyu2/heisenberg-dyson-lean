module
public import Dyson.Core.Process.Spatial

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
variable {Y : Type} [Fintype Y] [DecidableEq Y] {d B : ℕ} [NeZero d]
variable {S : Set Ω} {f : Ω → ℝ}
open Dyson.Core.Ergodic

def Stable (μ : ProbabilityMeasure Ω) (d : ℕ) (S : Set Ω) : Prop :=
  ∀ v : Point, (shift (d • v) ⁻¹' S) =ᵐ[(μ : Measure Ω)] S

def homeo (v : Point) : Ω ≃ₜ Ω where
  toFun := shift v
  invFun := shift (-v)
  left_inv ω := by rw [shift_add, add_neg_cancel,shift_zero]
  right_inv ω := by rw [shift_add,neg_add_cancel,shift_zero]
  continuous_toFun := shift_cont _
  continuous_invFun := shift_cont _

theorem Stable.step (hS : Stable μ d S) (hμ : Realizes s μ) (hs : 0 ≤ s)
    [NeZero B] (j : Site B) (f : Ω → ℝ) :
    ∫ x in S, f (shift (steps d B j) x) ∂(μ : Measure Ω) =
      ∫ x in S, f x ∂(μ : Measure Ω) := by
  have he : steps d B j = d • steps 1 B j := by
    funext i;simp [steps]
  rw [he,setIntegral_congr_set (hS _).symm]
  exact (hμ.preserving hs _).setIntegral_preimage_emb (homeo _).measurableEmbedding f S

theorem Stable.estimate (hS : Stable μ d S) (hμ : Realizes s μ) (hs : 0 ≤ s)
    (hf : Integrable f (μ : Measure Ω)) (a : ℝ) (B : ℕ) [NeZero B] :
    |(∫ ω in S, f ω ∂(μ : Measure Ω)) - (μ : Measure Ω).real S * a| ≤
      ∫ ω, |fluct (steps d B) f a ω| ∂(μ : Measure Ω) := by
  have hi (j : Site B) : Integrable (fun x => f (shift (steps d B j) x)) (μ : Measure Ω) :=
    (hμ.preserving hs _).integrable_comp_of_integrable hf
  have hI : Integrable (fluct (steps d B) f a) (μ : Measure Ω) :=
    (integrable_finsetSum _ fun j _ => (hi j).sub (integrable_const a)).div_const _
  have he : ∫ ω in S, fluct (steps d B) f a ω ∂(μ : Measure Ω) =
      (∫ ω in S, f ω ∂(μ : Measure Ω)) - (μ : Measure Ω).real S * a := by
    unfold fluct
    rw [integral_div,integral_finsetSum]
    simp_rw [integral_sub (hi _).integrableOn (integrable_const a),
      hS.step hμ hs _ _,setIntegral_const,smul_eq_mul]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀]
    · exact_mod_cast Fintype.card_ne_zero
    · exact fun j _ => ((hi j).sub (integrable_const a)).integrableOn
  rw [← he,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hI.norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem Stable.factor (hS : Stable μ d S) (hμ : Realizes s μ) (H : Ordered s)
    {A : Set Ω} (hA : A ∈ family) :
    (μ : Measure Ω).real (A ∩ S) = (μ : Measure Ω).real S * (μ : Measure Ω).real A := by
  obtain ⟨D,F,hF,he⟩ := local_indicator hA
  have hl := hμ.average H (fun i : D => i.val.1) (fun i => i.val.2) hF d
  rw [← he] at hl
  have ha := ge_of_tendsto hl (Eventually.of_forall fun B =>
    hS.estimate hμ H.warm.le (indicator_integrable μ A hA) _ (B+1))
  rw [setIntegral_indicator (measurable hA),integral_indicator_one (measurable hA),
    Set.inter_comm] at ha
  simpa [Pi.one_def, setIntegral_const] using
    (sub_eq_zero.mp (abs_nonpos_iff.mp ha))

theorem Stable.independent (hS : Stable μ d S) (hμ : Realizes s μ) (H : Ordered s) :
    (μ : Measure Ω).restrict S = (μ : Measure Ω) S • (μ : Measure Ω) := by
  have : IsFiniteMeasure ((μ : Measure Ω) S • (μ : Measure Ω)) :=
    ⟨by simp [smul_apply,measure_lt_top]⟩
  apply agree
  intro A hA
  rw [measureReal_def,Measure.restrict_apply (measurable hA),measureReal_def,
    smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  exact hS.factor hμ H hA

theorem Realizes.ergodic (hμ : Realizes s μ) (H : Ordered s)
    (hS : Stable μ d S) (hm : MeasurableSet S) :
    (μ : Measure Ω).real S = 0 ∨ (μ : Measure Ω).real S = 1 := by
  have he := congrArg (fun P : Measure Ω => P.real S) (hS.independent hμ H)
  simp only [measureReal_def,Measure.restrict_apply hm,Set.inter_self,smul_apply,
    smul_eq_mul,ENNReal.toReal_mul] at he
  by_cases h : (μ : Measure Ω).real S = 0
  · exact .inl h
  right
  exact mul_left_cancel₀ h (he.symm.trans (mul_one _).symm)

end Dyson.Core.Process
