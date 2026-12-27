module
public import Dyson.Core.Diamagnetic.Bound

@[expose] public section
noncomputable section
namespace Dyson.Core.Diamagnetic
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Curvature
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι E : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {P Q A B H F : Mat ι} {a : Lift α}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J u v : ℝ}

def east (L : ℕ) [NeZero L] (u : ℝ) (e : Edge L) := u * (axis e : ℝ)

theorem hop_east (u : ℝ) (e : Edge L) :
    hop e.1 (tip e) (east L u e) = transport u (bond e) := by
  ext σ τ
  simp only [hop,Matrix.of_apply,east,flux,Complex.ofReal_exp,Complex.ofReal_mul,
    transport_apply,paint_bond,bond_current]
  split
  · congr 1; ring
  rfl

theorem budget_east (L : ℕ) [NeZero L] (s u : ℝ) :
    budget s (east L u) = s*((L:ℝ)^3 * (Real.cosh (2*u)-1)) := by
  rw [budget,Fintype.sum_prod_type]
  simp [east,axis,Fin.sum_univ_succ]
  left; ring

theorem partition_bound (L : ℕ) [NeZero L] (hs : 0 ≤ s) (h u : ℝ) :
    ‖partition bond 1 s (field (Site L) h) u‖ ≤
      Real.exp (s*((L:ℝ)^3*(Real.cosh (2*u)-1))) * trExp (torusOp L s h) := by
  have he := tilt_bound Prod.fst tip s h (east L u) hs
  rw [field_partition,hamiltonian,smul_smul,neg_mul_neg,Complex.ofReal_one,one_mul]
  simpa only [budget_east,tilted,hop_east,exchange,torusOp] using he

theorem cosh_small (hu : |u| ≤ 1/2) : Real.cosh (2*u)-1 ≤ 4*u^2 := by
  have h₁ := sq_le_sq.mpr (show |u| ≤ |(1:ℝ)/2| by simpa using hu)
  let a := (2*u)^2/2
  have h₂ : a ≤ 1/2 := by unfold a; nlinarith
  have h₃ : 1/(1-a) ≤ 1+4*u^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-a)).mpr
    unfold a
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg u)]
  have he := (Real.cosh_le_exp_half_sq (2*u)).trans
    ((Real.exp_bound_div_one_sub_of_interval (by unfold a; positivity : 0 ≤ a)
      (by linarith)).trans h₃)
  linarith

def beam (L : ℕ) := 1/(2*Real.sqrt ((L:ℝ)^3))

theorem beam_pos (L : ℕ) [NeZero L] : 0 < beam L := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  unfold beam; positivity
theorem beam_sq (L : ℕ) [NeZero L] : (L:ℝ)^3*(4*beam L^2) = 1 := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  rw [beam,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem scaled_bound (L : ℕ) [NeZero L] (hs : 0 ≤ s) (h : ℝ) (hu : |u| = beam L) :
    ‖partition bond 1 s (field (Site L) h) u‖ ≤ Real.exp s * trExp (torusOp L s h) := by
  have hv : (1:ℝ) ≤ (L:ℝ)^3 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L))
  have hh := beam_sq L
  have hc := beam_pos L
  refine (partition_bound L hs h u).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hs ?_)) (trExp_pos (torusOp_hermitian _ _ _)).le)
  rw [← hu,sq_abs] at hh
  have he : |u| ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg u),sq_abs u]
  exact (mul_le_mul_of_nonneg_left (cosh_small he) (by positivity)).trans_eq hh

end Dyson.Core.Diamagnetic
