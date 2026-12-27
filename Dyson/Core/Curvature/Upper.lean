module
public import Dyson.Core.Curvature.Axes

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


theorem kZ_le (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r q : ℝ) :
    kZ L s r q ≤ 12*s * joint L s r q :=
  stress_upper hs (orth_sector _ r q) (sector_sat L s r q)

theorem p_rev (s : ℝ) (P : Op (Site L)) : p s (rev P) = p s P := by
  rw [p,p,size,size,rev_trace,rotateOp,base,(glob_sat L s basis).exp_right.eq,
    mul_assoc,global_mul,basis_right,global_one,mul_one]

theorem kY_le (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r q : ℝ) :
    kY L s r q ≤ 12*s * joint L s r q := by
  have he := stress_upper hs (orth_sector (Site L) r q).rev'
    (((glob_sat L s dualBasis).mul_left (sector_sat L s r q)).mul_left (glob_sat L s basis))
  rw [p_rev] at he
  exact he

theorem orth_zero (ha : A.IsHermitian) (hp : Orth P) (he : size (P*exp A) = 0) : P = 0 := by
  have hh : P.IsHermitian := hp.symm
  change moment P (exp A) = 0 at he
  rw [moment_spectral hh] at he
  have hn (i : ι) : 0 ≤ hh.eigenvalues i := by
    have ht := restrict_value (A := (0:Mat ι)) hh (by rw [exp_zero,mul_one,hp.idem]) i
    rcases ht with h|h
    · exact h.ge
    rw [← h]
    exact (positive_diagonal (isHermitian_zero) _ _).le
  have hv : hh.eigenvalues = 0 := by
    funext i
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hn j) (positive_diagonal ha hh.eigenvectorUnitary⁻¹ j).le)).mp
      he i (mem_univ i))).resolve_right (positive_diagonal ha _ _).ne'
  rw [spectral hh,hv]; simp [change,rd]

theorem sector_zero (hz : joint L s r q = 0) : sector (Site L) r q = 0 := by
  apply orth_zero (torusOp_hermitian L s 0) (orth_sector _ _ _)
  exact (div_eq_zero_iff.mp hz).resolve_right (trExp_pos (torusOp_hermitian _ _ _)).ne'

theorem k_zero (hs : 0 ≤ s) (hz : joint L s r q = 0) :
    kZ L s r q = 0 ∧ kY L s r q = 0 ∧ kS L s r q = 0 := by
  simp only [kS,kZ,kY,sector_zero hz,rev,mul_zero,zero_mul,stress_zero hs,add_zero,and_self]

theorem kS_sum (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r : ℝ) :
    ∑ q ∈ values (mag (α := Site L)), kS L s r q = 3 * stress s (sphere (Site L) r) := by
  have he : ∑ q ∈ values (mag (α := Site L)), rev (sector (Site L) r q) =
      sphere (Site L) r := by
    unfold rev
    rw [← Finset.sum_mul,← Finset.mul_sum,sector_levels]
    exact rev_sphere _ _
  simp only [kS,kZ,kY,sum_add_distrib,← Finset.mul_sum,← stress_sum hs,he,sector_levels]
  ring

end Dyson.Core.Curvature
