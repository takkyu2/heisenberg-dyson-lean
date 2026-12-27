module
public import Dyson.Core.Layers.Tape
public import Dyson.Core.Layers.Generator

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

theorem match_layer (p : ι → Noise) (n : Size) (B : ℕ) (s t h : ℝ) (u v : ℂ)
    (j : Choice ι n) :
    sample (together (drift n s t B) (drift n s t B)) (together (bias n t u) (bias n t v))
      (fun i => together (kick p n i) (kick p n i)) t h j =
      layer p n B s t h u j ⊗ₖ layer p n B s t h v j := by
  simp only [sample,layer,scale,← scale_together]
  have he (A B : Sys n) : exp (together A B) = exp A ⊗ₖ exp B := FreeEnergy.separated _ _
  simp only [mul_kronecker_mul]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (he _ _) (he _ _)) (he _ _)

def moment (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ) (u v : ℂ) :=
  normalized (fun a : Ω ι n k => raw p n B s t k a u * raw p n B s t k a v)

theorem pair_eq (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ) (u v : ℂ) :
    trace (normalized (sample (together (drift n s t B) (drift n s t B))
      (together (bias n t u) (bias n t v)) (fun i => together (kick p n i) (kick p n i))
      t (k:ℝ)⁻¹) ^ k) = moment p n B s t k u v := by
  rw [tape_pow,normalized,trace_smul,trace_sum,moment,normalized]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show sample (together (drift n s t B) (drift n s t B))
      (together (bias n t u) (bias n t v)) (fun i => together (kick p n i) (kick p n i))
      t (k:ℝ)⁻¹ =
      fun j => layer p n B s t (k:ℝ)⁻¹ u j ⊗ₖ layer p n B s t (k:ℝ)⁻¹ v j from
        funext (match_layer _ _ _ _ _ _ _ _),tape_kron,trace_kronecker]
  rfl

theorem continuous_pair (n : Size) (t : ℝ) :
    Continuous (fun z : ℂ × ℂ => together (bias n t z.1) (bias n t z.2)) := by
  unfold together bias
  have hl : Continuous (left (Spin (Site n.val)) : Sys n → Dup n) :=
    (left (α := Spin (Site n.val)) (Spin (Site n.val))).toLinearMap.continuous_of_finiteDimensional
  have hr : Continuous (right (Spin (Site n.val)) : Sys n → Dup n) :=
    (right (ι := Spin (Site n.val)) (Spin (Site n.val))).toLinearMap.continuous_of_finiteDimensional
  have c1 : Continuous (fun z : ℂ × ℂ => t • z.1 • Z n) := by fun_prop
  have c2 : Continuous (fun z : ℂ × ℂ => t • z.2 • Z n) := by fun_prop
  exact (hl.comp c1).add (hr.comp c2)

theorem moment_limit {K : Type} [TopologicalSpace K] [CompactSpace K]
    (p : ι → Noise) (n : Size) (B : ℕ) (s : ℝ) (ht : 0 < t)
    (f g : C(K,ℂ)) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, dist (moment p n B s t k (f x) (g x))
      (trace (exp (full p n B s t (f x) (g x)))) < ε := by
  let D := ContinuousMap.const K (together (drift n s t B) (drift n s t B))
  let F : C(K,Dup n) := ⟨fun x => together (bias n t (f x)) (bias n t (g x)),
    (continuous_pair n t).comp (f.continuous.prodMk g.continuous)⟩
  let G (i : Slot ι n) := ContinuousMap.const K (together (kick p n i) (kick p n i))
  have hc : UniformContinuous (trace : Dup n → ℂ) :=
    (Matrix.traceLinearMap (Spin (Site n.val) × Spin (Site n.val)) ℂ ℂ).toContinuousLinearMap.uniformContinuous
  filter_upwards [uniform D F G ht trace hc hε] with k hk
  intro x
  rw [← pair_eq]
  exact hk x

end Dyson.Core.Layers
