module
public import Dyson.Bloch.SumRule
public import Dyson.Core.Convex

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Angular NormedSpace
variable {L : ℕ} [NeZero L] {s h : ℝ}

theorem exp_field (L : ℕ) [NeZero L] (s h : ℝ) :
    exp (torusOp L s h) =
      field (Site L) h * exp ((-(↑(1:ℝ):ℂ)) • hamiltonian bond s 0) := by
  have hz := torusOp_eq L 1 s h
  rw [one_mul] at hz
  have hc : Commute (Mz (Site L)) (exchange bond 0) := by
    change _ * _ = _ * _
    unfold exchange
    rw [Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun e _ => (Mz_commute _ _).eq
  rw [hz,field_exp,hamiltonian,Matrix.exp_add_of_commute _ _
    (((hc.smul_left (h:ℂ)).smul_right (-(s:ℂ))).smul_right (-(↑(1:ℝ):ℂ)))]

def datum (h : ℝ) (g : Spin (Site L) → ℝ) :=
  diagonal fun σ => g σ * Real.exp (h * mag σ)

theorem datum_complex (h : ℝ) (g : Spin (Site L) → ℝ) :
    complexify (datum h g) = rd g * field (Site L) h := by
  rw [rd,field,diagonal_mul_diagonal]
  ext σ τ
  by_cases ht : σ = τ <;> simp [datum,complexify,ht,Complex.ofReal_exp]

theorem datum_sum (hs : 0 ≤ s) (h : ℝ) (g : Spin (Site L) → ℝ) :
    seamSum s (datum h g) 0 = ∑ σ, spinMass s σ * (g σ * Real.exp (h * mag σ)) := by
  apply (seamSum_hasSum hs _ 0).unique
  have he := hasSum_sum (s := univ) (fun σ _ =>
    (spinMass_hasSum hs σ).mul_right (g σ * Real.exp (h * mag σ)))
  convert he using 1
  funext ω
  unfold seamMoment
  rw [Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases ht : paint (run bond ω) σ = σ
  · simp [datum,closedWeight,ht]
  · simp [datum,closedWeight,ht,Ne.symm ht]

theorem diagonal_trace (hs : 0 ≤ s) (h : ℝ) (g : Spin (Site L) → ℝ) :
    wt (torusOp L s h) (rd g) = trExp (torusOp L s h) * ∑ σ, spinLaw s h σ * g σ := by
  have he := seamSum_base 1 s (by simpa using hs) (datum h g)
  rw [one_mul,datum_sum hs,datum_complex,seamZ,partition,twist,Complex.ofReal_zero,
    mul_zero,zero_div,one_mul,mul_assoc,← exp_field] at he
  have hv : vacuum (Edge L) s ≠ 0 := Real.exp_ne_zero _
  apply mul_left_cancel₀ hv
  rw [wt,trace_mul_comm,← mul_assoc,← fieldZ_trace _ hs]
  have ht := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at ht
  rw [ht]
  simp only [Finset.mul_sum,spinLaw]
  apply sum_congr rfl
  intro σ _
  field_simp [(fieldZ_positive (L := L) hs h).ne']

theorem mag_trace (hs : 0 ≤ s) (h : ℝ) :
    wt (torusOp L s h) (Mz (Site L)) =
      trExp (torusOp L s h) * (mL L s h * (L:ℝ)^3) := by
  rw [mL,div_mul_cancel₀ _ (volume_pos L).ne']
  exact diagonal_trace hs h mag

end Dyson.Bloch
