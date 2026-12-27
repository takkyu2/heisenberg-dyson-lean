module
public import Dyson.Core.Sectors
public import Dyson.Core.Convex

/-! The Gibbs law of the total spin and its magnetic level. The ladder
trace identity compares adjacent weights even in the presence of
arbitrary multiplicity of an energy or total-spin eigenvalue. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Angular
open Matrix Quantum NormedSpace

variable {α : Type} [Fintype α] [DecidableEq α]

theorem ladder_trace {B : Op α} (hb : Commute (U α) B) (r q : ℝ) :
    r = q*(q+1) ∨ trace (sector α r q * B) = trace (sector α r (q+1) * B) := by
  by_cases he : r = q*(q+1)
  · exact Or.inl he
  right
  have hne : ((r-q*(q+1):ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr he
  have h : trace (sector α r q * (D α * U α) * B) =
      trace (sector α r (q+1) * (U α * D α) * B) := by
    rw [← mul_assoc (sector α r q), mul_assoc _ (U α) B, hb.eq, ← mul_assoc,
      trace_mul_cycle, ← mul_assoc (U α), sector_shift, mul_assoc (sector α r (q+1))]
  rw [sector_du, sector_ud, show q+1-1=q by ring, mul_comm (q+1),
    Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at h
  exact mul_left_cancel₀ hne h

def sectorWeight (A : Op α) (r q : ℝ) :=
  (trace (sector α r q * exp A)).re / trExp A

def sphereWeight (A : Op α) (r : ℝ) :=
  (trace (sphere α r * exp A)).re / trExp A

def levelWeight (A : Op α) (q : ℝ) :=
  (trace (level α q * exp A)).re / trExp A

theorem sector_nonneg {A : Op α} (ha : A.IsHermitian) (r q : ℝ) :
    0 ≤ sectorWeight A r q := div_nonneg
  (projected_nonneg ha (sector_star r q) (sector_idem r q)) (trExp_pos ha).le

theorem sphere_marginal (A : Op α) (r : ℝ) :
    (∑ q ∈ values (mag (α := α)), sectorWeight A r q) = sphereWeight A r := by
  unfold sectorWeight sphereWeight
  rw [← Finset.sum_div, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sector_levels]

theorem level_marginal (A : Op α) (q : ℝ) :
    (∑ r ∈ radiiSq α, sectorWeight A r q) = levelWeight A q := by
  unfold sectorWeight levelWeight
  rw [← Finset.sum_div, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sector_spheres]

theorem sphere_nonneg {A : Op α} (ha : A.IsHermitian) (r : ℝ) :
    0 ≤ sphereWeight A r := by
  rw [← sphere_marginal]
  exact Finset.sum_nonneg (fun _ _ => sector_nonneg ha _ _)

theorem sphere_total {A : Op α} (ha : A.IsHermitian) :
    (∑ r ∈ radiiSq α, sphereWeight A r) = 1 := by
  unfold sphereWeight
  rw [← Finset.sum_div, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sphere_sum, one_mul]
  exact div_self (trExp_pos ha).ne'

theorem sector_off (A : Op α) (r : ℝ) {q : ℝ} (h : q ∉ values (mag (α := α))) :
    sectorWeight A r q = 0 := by
  simp [sectorWeight, sector_level_off r h]

theorem level_mgf (B : Op α) (h : ℝ) :
    (∑ q ∈ values (mag (α := α)), Real.exp (h*q) * levelWeight B q) =
      (trace (field α h * exp B)).re / trExp B := by
  have he : (∑ q ∈ values (mag (α := α)), (Real.exp (h*q):ℂ) • level α q) =
      field α h := by
    ext σ τ
    by_cases hστ : σ = τ
    · subst τ
      simp [Matrix.sum_apply, level, cut, field, mul_ite, mem_values, Complex.ofReal_exp]
    · simp [Matrix.sum_apply, level, cut, field, hστ]
  rw [← he, Finset.sum_mul, trace_sum, Complex.re_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, levelWeight, mul_div_assoc]

variable (L : ℕ) [NeZero L]

theorem gibbs_commute_U (s : ℝ) :
    Commute (U (Site L)) (exp (torusOp L s 0)) := by
  have he : torusOp L s 0 = (s:ℂ) • exchange bond 0 := by
    simp only [torusOp, exponentOp, pair_bond, exchange, Complex.ofReal_zero, zero_smul, zero_add]
  rw [he]
  exact copies_gibbs bond _ raise

def joint (s r q : ℝ) := sectorWeight (torusOp L s 0) r q
def spinSquaredLaw (s r : ℝ) := sphereWeight (torusOp L s 0) r

theorem joint_shift (s r q : ℝ) :
    r = q*(q+1) ∨ joint L s r q = joint L s r (q+1) := by
  rcases ladder_trace (gibbs_commute_U L s) r q with h|h
  · exact Or.inl h
  · right; rw [joint,joint,sectorWeight,sectorWeight,h]

theorem joint_nonneg (s r q : ℝ) : 0 ≤ joint L s r q :=
  sector_nonneg (torusOp_hermitian _ _ _) r q

theorem joint_mgf (s h : ℝ) :
    (∑ r ∈ radiiSq (Site L), ∑ q ∈ values (mag (α := Site L)),
      Real.exp (h*q) * joint L s r q) = Real.exp (phiL L s h * (L:ℝ)^3) := by
  unfold joint
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, level_marginal]
  rw [level_mgf]
  have he : trace (field (Site L) h * exp (torusOp L s 0)) =
      trace (exp (torusOp L s h)) := by
    have hz := torusOp_eq L 1 s 0
    rw [one_mul, Complex.ofReal_zero, zero_smul, zero_add] at hz
    have hh := torusOp_eq L 1 s h
    rw [one_mul] at hh
    rw [hz, hh]
    exact field_partition bond 1 s h 0
  rw [he, phiL, density, density, ← sub_div, div_mul_cancel₀ _ (volume_pos L).ne',
    logZ, logZ, Real.exp_sub, Real.exp_log (trExp_pos (torusOp_hermitian _ _ _)),
    Real.exp_log (trExp_pos (torusOp_hermitian _ _ _))]
  rfl

end Dyson.Core.Angular
