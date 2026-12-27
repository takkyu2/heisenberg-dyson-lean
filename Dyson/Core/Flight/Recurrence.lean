module
public import Dyson.Core.Flight.Scalar

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


open scoped Matrix.Norms.Operator

variable {F G : ℕ → M α}

theorem recurrence_bound (h : ∀ n, F (n+1) = F n*K + G n)
    (hg : Summable G) (hk : ‖K‖ < 1) :
    Summable F := by
  apply Summable.of_norm
  refine summable_of_sum_range_le (fun i => norm_nonneg (F i))
    (c := (‖F 0‖ + ∑' n, ‖G n‖)/(1-‖K‖)) (fun n => ?_)
  rw [le_div_iff₀ (by linarith)]
  have he : ∑ i ∈ range n, ‖F (i+1)‖ ≤
      (∑ i ∈ range n, ‖F i‖)*‖K‖ + ∑' i, ‖G i‖ := by
    apply le_trans _ (add_le_add le_rfl
      (hg.norm.sum_le_tsum (range n) (fun _ _ => norm_nonneg _)))
    rw [sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => by rw [h]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
  have ht := sum_range_succ' (fun i => ‖F i‖) n
  rw [sum_range_succ] at ht
  linarith [norm_nonneg (F n)]

theorem recurrence_sum (h : ∀ n, F (n+1) = F n*K + G n)
    (hg : HasSum G X) (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) :
    HasSum F ((F 0+X)*(1-K)⁻¹) := by
  have hf := (recurrence_bound h hg.summable hk).hasSum
  have hh := ((hasSum_nat_add_iff' 1).mpr hf).unique
    (show HasSum (fun n => F (n+1)) ((∑' n, F n)*K+X) from
      (by simp_rw [h]; exact (hf.mul_right K).add hg))
  simp only [sum_range_one] at hh
  have he : (∑' n, F n) * (1-K) = F 0+X := by
    rw [Matrix.mul_sub,mul_one]
    have hx : X = (∑' n, F n) - F 0 - (∑' n, F n)*K := by rw [hh]; abel
    rw [hx]; abel
  rw [← he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]
  exact hf

theorem sum_power (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det) :
    HasSum (fun n : ℕ => K^n) (1-K)⁻¹ := by
  simpa using recurrence_sum (F := fun n => K^n) (G := fun _ => 0)
    (fun n => by simp [pow_succ]) hasSum_zero hk hu

theorem trace_sum {F : ℕ → M α} (h : HasSum F X) :
    HasSum (fun n => trace (F n)) (trace X) := by
  let t := (Matrix.traceLinearMap α ℝ ℝ).toContinuousLinearMap
  exact h.mapL t

theorem norm_bound (h : ∀ i, ∑ j, |K i j| ≤ a) (ha : 0 ≤ a) : ‖K‖ ≤ a := by
  rw [Matrix.linfty_opNorm_def]
  change ((↑(univ.sup (fun i => ∑ j, ‖K i j‖₊)) : ℝ)) ≤ a
  exact_mod_cast (show (univ.sup (fun i => ∑ j, ‖K i j‖₊)) ≤ (⟨a,ha⟩:NNReal) by
    refine Finset.sup_le fun i _ => ?_
    apply NNReal.coe_le_coe.mp
    simpa using! h i)

end Dyson.Core.Flight
