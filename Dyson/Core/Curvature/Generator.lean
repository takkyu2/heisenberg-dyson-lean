module
public import Dyson.Core.Curvature.Bond

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


def K (L : ℕ) [NeZero L] (s : ℝ) (k : ℕ) (x : ℝ) : Op (Site L) :=
  (s:ℂ) • ∑ e : Edge L, jet (bond e) k x

theorem K_herm (L : ℕ) [NeZero L] (s : ℝ) (k : ℕ) (x : ℝ) :
    (K L s k x).IsHermitian :=
  (hermitian_sum _ (fun e => jet_herm e k x)).smul (adjoint_real s)

theorem K_zero : K L s 0 0 = torusOp L s 0 := by
  simp only [K,jet_zero,Complex.ofReal_zero,mul_zero,torusOp,exponentOp,pair_bond,zero_smul,
    zero_add]

theorem K_cont (L : ℕ) [NeZero L] (s : ℝ) : Continuous (K L s 0) :=
  (continuous_const (y := (s:ℂ))).smul (continuous_finsetSum univ fun e : Edge L => fun _ => jet_cont (bond e))

theorem K_first (L : ℕ) [NeZero L] (s : ℝ) :
    Tendsto (slope₁ (K L s 0)) (𝓝[≠] 0) (𝓝 (K L s 1 0)) := by
  have ht := (tendsto_const_nhds (x := (s:ℂ))).smul (tendsto_finsetSum univ
    fun e : Edge L => fun _ => jet_first (bond e))
  refine ht.congr fun x => ?_
  simp only [K,slope₁,← Finset.smul_sum,Finset.sum_sub_distrib,← smul_sub,smul_comm (s:ℂ)]

theorem K_second (L : ℕ) [NeZero L] (s : ℝ) :
    Tendsto (slope₂ (K L s 0)) (𝓝[≠] 0) (𝓝 (K L s 2 0)) := by
  have ht := (tendsto_const_nhds (x := (s:ℂ))).smul (tendsto_finsetSum univ
    fun e : Edge L => fun _ => jet_second (bond e))
  refine ht.congr fun x => ?_
  simp only [K,slope₂,← Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← smul_sub,← smul_add,smul_comm (s:ℂ)]

theorem K_selection (L : ℕ) [NeZero L] (s : ℝ) (hg : 1 < |radius r - radius t|) :
    sphere (Site L) r * K L s 1 0 * sphere (Site L) t = 0 := by
  simp only [K,jet_one,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,
    velocity_selection hg,smul_zero,sum_const_zero]

theorem K_seam (P : Op (Site L)) (s x : ℝ) :
    seamZ 1 s P (L*x) =
      (vacuum (Edge L) s:ℂ) * trace (P * exp (K L s 0 x)) := by
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h : twist L (↑((L:ℝ)*x)) = Complex.I*x := by
    rw [twist,Complex.ofReal_mul,Complex.ofReal_natCast]
    field_simp
  simp only [seamZ,one_mul,partition,hamiltonian,smul_smul,neg_mul_neg,Complex.ofReal_one,
    h,K,jet_zero,exchange]

end Dyson.Core.Curvature
