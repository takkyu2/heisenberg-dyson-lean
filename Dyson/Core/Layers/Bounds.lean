module
public import Dyson.Core.Layers.Pair
public import Dyson.Core.Layers.Complex

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate
open scoped Matrix.Norms.Operator

variable {k : ℕ}

theorem lower_pair (n : Size) (s x y : ℝ) (ht : 0 < t)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term) :
    ∀ᶠ k in atTop, Real.exp (two n B W p s t x y + 2*logZ (H n s))/2 ≤
      ‖moment p n B s t k x y‖ := by
  let M := Real.exp (two n B W p s t x y + 2*logZ (H n s))
  filter_upwards [moment_limit p n B s ht (ContinuousMap.const Unit (x:ℂ))
    (ContinuousMap.const Unit (y:ℂ)) (show 0 < M/2 by unfold M; positivity)] with k hk
  have hdist := hk ()
  rw [dist_eq_norm] at hdist
  have hu := (abs_norm_sub_norm_le _ _).trans_lt hdist
  simp only [ContinuousMap.const_apply,real_eq n s t x y hp] at hu
  unfold M at hu
  linarith only [(abs_lt.mp hu).1]

theorem upper_pair (n : Size) (s : ℝ) (ht : 0 < t)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term) :
    ∀ᶠ k in atTop, ∀ w : ℂ, ‖w‖ ≤ 4 → ∀ a : ℝ, 0 ≤ a →
      two n B W p s t w.re (-w.re) ≤ a →
      ‖moment p n B s t k w (-conj w)‖ ≤ 2*Real.exp (a + 2*logZ (H n s)) := by
  let f : C(↥(Metric.closedBall (0:ℂ) 4),ℂ) := ⟨fun w => w.val, continuous_subtype_val⟩
  let g : C(↥(Metric.closedBall (0:ℂ) 4),ℂ) := ⟨fun w => -conj w.val, by fun_prop⟩
  have hu := moment_limit p n B s ht f g (Real.exp_pos (2*logZ (H n s)))
  filter_upwards [hu] with k hk
  intro w hw a ha hv
  have hdist := hk ⟨w,mem_closedBall_zero_iff.mpr hw⟩
  rw [dist_eq_norm] at hdist
  have he := (abs_norm_sub_norm_le _ _).trans_lt hdist
  change |‖moment p n B s t k w (-conj w)‖ - ‖trace (exp (full p n B s t w (-conj w)))‖| < _ at he
  have h₁ := (complex_le n s t w hp).trans (Real.exp_le_exp.mpr
    (add_le_add_left hv (2*logZ (H n s))))
  have h₂ : Real.exp (2*logZ (H n s)) ≤ Real.exp (a+2*logZ (H n s)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith only [h₁,h₂,(abs_lt.mp he).2]

theorem norm_mean {E : Type} [Fintype E] [Nonempty E] (f : E → ℂ) :
    ‖∑ j, f j‖ = (Fintype.card E:ℝ) * ‖normalized f‖ := by
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

theorem diagonal (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ) (w : ℂ) :
    ∑ a : Ω ι n k, ‖raw p n B s t k a w‖^2 =
      (Fintype.card (Ω ι n k):ℝ) * ‖moment p n B s t k w (-conj w)‖ := by
  unfold moment
  rw [← norm_mean]
  simp only [raw_flip,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs]
  exact (abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

end Dyson.Core.Layers
