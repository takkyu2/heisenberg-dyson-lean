module
public import Dyson.Core.Diamagnetic.Mesh

@[expose] public section
noncomputable section
namespace Dyson.Core.Diamagnetic
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Curvature
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι E : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {P Q A B H F : Mat ι} {a : Lift α}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J u v : ℝ}

open Arc Exposure Sweeps HalfPlane Dilute
open scoped Matrix.Norms.Operator

theorem scalar (r : ℝ) : exp (r • (1 : Mat ι)) = Real.exp r • (1 : Mat ι) := by
  let φ : ℝ →ₐ[ℝ] Mat ι := Algebra.ofId ℝ _
  have he (t : ℝ) : φ t = t • (1 : Mat ι) := Algebra.algebraMap_eq_smul_one _
  rw [Real.exp_eq_exp_ℝ,← he,← he]
  exact (NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional r).symm

def flow (L : ℕ) [NeZero L] (s u : ℝ) :=
  exp (s • ∑ e : Edge L, (pulseM u e-1))

theorem flow_eq (L : ℕ) [NeZero L] (s u : ℝ) :
    (flow L s u)ᵀ = (vacuum (Edge L) s:ℂ) • exp ((-(1:ℂ)) • hamiltonian (bond (L:=L)) s u) := by
  rw [flow,← Matrix.exp_transpose,transpose_smul,Matrix.transpose_sum]
  simp only [pulseM,reflect,transpose_sub,transpose_one,transpose_transpose]
  have he : s • ∑ e : Edge L, (transport u (bond e)-1) =
      (-(Fintype.card (Edge L)*s : ℝ)) • (1 : Op (Site L)) + s • exchange bond u := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,neg_smul,mul_comm s,sub_eq_neg_add]; rfl
  rw [he,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),scalar,Matrix.smul_mul,
    Matrix.one_mul,hamiltonian,smul_smul,neg_mul_neg,one_mul,vacuum,Complex.coe_smul,Complex.coe_smul]

def stage (L : ℕ) [NeZero L] (u p : ℝ) (n : ℕ) := orderedStep (pulseM u) 1 p (sweep L) ^ n

def signal (L : ℕ) [NeZero L] (h u p : ℝ) (n : ℕ) :=
  (trace (field (Site L) h * (stage L u p n)ᵀ)).re

def target (L : ℕ) [NeZero L] (s h u : ℝ) :=
  vacuum (Edge L) s * (partition bond 1 s (field (Site L) h) u).re

theorem signal_limit (L : ℕ) [NeZero L] (hs : Bracket s k) (h u : ℝ) :
    Tendsto (fun j => signal L h u (dt s k j) (slices k j)) atTop (𝓝 (target L s h u)) := by
  have ht : Tendsto (fun j => stage L u (dt s k j) (slices k j)) atTop (𝓝 (flow L s u)) := by
    refine mesh_product (f := fun p => orderedStep _ 1 p (sweep L)) (step_zero _ _ _) ?_
      hs.dt_ne (full_duration s k)
    simpa [sweep] using! step_deriv (pulseM (L := L) u) 1 (sweep L)
  let f := fun X : Op (Site L) => (trace (field (Site L) h * Xᵀ)).re
  have hf : Continuous f := by unfold f; fun_prop
  have he : f (flow L s u) = target L s h u := by
    simp only [f,flow_eq,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,target,partition,Complex.ofReal_one]
  rw [← he]
  exact (hf.tendsto _).comp ht

theorem signal_zero (L : ℕ) [NeZero L] (hs : 0 ≤ s) (h : ℝ) :
    target L s h 0 = fieldZ L s h := by
  have he := fieldZ_z (L := L) 1 s (by simpa) h
  simpa [target,zGenerating,seamZ,twist] using congrArg Complex.re he

end Dyson.Core.Diamagnetic
