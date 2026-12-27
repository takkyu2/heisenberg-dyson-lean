module
public import Dyson.Core.Layers.Pulse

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

variable {A K : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormedAlgebra ℚ A]
  [TopologicalSpace K] [CompactSpace K]

theorem exp_eval (f : C(K,A)) (x : K) : exp f x = exp (f x) := by
  let e : C(K,A) →+* A :=
    { toFun := fun g => g x
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact NormedSpace.map_exp e (ContinuousMap.evalCLM ℝ (M := A) x).continuous f

variable [Nonempty ι]

theorem pulse_eval (D F : C(K,A)) (G : ι → C(K,A)) (ht : 0 < t) (hh : 0 < h) (x : K) :
    pulse D F G t h x = normalized (sample (D x) (F x) (fun i => G i x) t h) := by
  simp only [pulse_eq D F G ht hh,normalized,sample,ContinuousMap.smul_apply,
    ContinuousMap.sum_apply,ContinuousMap.mul_apply,exp_eval]

theorem gen_eval (D F : C(K,A)) (G : ι → C(K,A)) (t : ℝ) (x : K) :
    exp (generator D F G t) x = exp (generator (D x) (F x) (fun i => G i x) t) := by
  simp only [generator,exp_eval,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.add_apply,ContinuousMap.pow_apply]

theorem uniform (D F : C(K,A)) (G : ι → C(K,A)) (ht : 0 < t)
    (φ : A → ℂ) (hc : UniformContinuous φ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x, dist
      (φ (normalized (sample (D x) (F x) (fun i => G i x) t (k:ℝ)⁻¹) ^ k))
      (φ (exp (generator (D x) (F x) (fun i => G i x) t))) < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  filter_upwards [Metric.tendsto_nhds.mp (pulse_limit D F G t) δ hδ,
    eventually_gt_atTop 0] with k hk hpos
  intro x
  apply hd
  rw [dist_eq_norm] at hk ⊢
  have hl := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ x) hk
  rw [ContinuousMap.sub_apply,ContinuousMap.pow_apply,pulse_eval D F G ht
    (show 0 < (k:ℝ)⁻¹ by positivity),gen_eval] at hl
  exact hl

end Dyson.Core.Layers
