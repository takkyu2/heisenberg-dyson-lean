module
public import Dyson.Core.Projector
public import Dyson.Core.Casimir

/-! Joint spectral sectors of the spin squared and its Z component.
The shift identity for the raising operator is proved entrywise. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Angular
open Matrix Quantum NormedSpace

variable {α : Type} [Fintype α] [DecidableEq α]

def sphere (α : Type) [Fintype α] [DecidableEq α] (r : ℝ) : Op α :=
  proj C_hermitian r

def level (α : Type) [Fintype α] (q : ℝ) : Op α := cut mag q
def sector (α : Type) [Fintype α] [DecidableEq α] (r q : ℝ) :=
  sphere α r * level α q

theorem sphere_level (r q : ℝ) : Commute (sphere α r) (level α q) :=
  cut_commute (proj_commute C_hermitian C_commute_Z.symm r).symm q

theorem sphere_U (r : ℝ) : Commute (U α) (sphere α r) :=
  proj_commute C_hermitian C_commute_U.symm r
theorem sphere_D (r : ℝ) : Commute (D α) (sphere α r) :=
  proj_commute C_hermitian C_commute_D.symm r

theorem sector_idem (r q : ℝ) : sector α r q * sector α r q = sector α r q := by
  unfold sector
  rw [mul_assoc, ← mul_assoc (level α q), (sphere_level r q).symm.eq, mul_assoc (sphere α r),
    level, cut_idem, ← mul_assoc, sphere, proj_idem]

theorem sector_star (r q : ℝ) : star (sector α r q) = sector α r q := by
  simp only [sector, sphere, level, star_mul, cut_star, proj_star]
  exact (sphere_level _ _).symm.eq

theorem sector_Z (r q : ℝ) : sector α r q * Mz α = (q:ℂ) • sector α r q := by
  rw [sector, mul_assoc, level]
  change sphere α r * (cut mag q * rd mag) = _
  rw [cut_eigen, Matrix.mul_smul]

theorem sector_C (r q : ℝ) : sector α r q * C α = (r:ℂ) • sector α r q := by
  rw [sector, (sphere_level r q).eq, mul_assoc, sphere, proj_eigen, Matrix.mul_smul]

theorem sector_du (r q : ℝ) :
    sector α r q * (D α * U α) = ((r-q*(q+1):ℝ) : ℂ) • sector α r q := by
  rw [du_eq, mul_sub, mul_sub, sector_C, ← mul_assoc, sector_Z, Matrix.smul_mul, sector_Z,
    smul_smul, ← sub_smul, ← sub_smul]
  push_cast; congr 1; ring

theorem sector_ud (r q : ℝ) :
    sector α r q * (U α * D α) = ((r-q*(q-1):ℝ) : ℂ) • sector α r q := by
  rw [ud_eq, mul_add, mul_sub, sector_C, ← mul_assoc, sector_Z, Matrix.smul_mul, sector_Z,
    smul_smul, ← sub_smul, ← add_smul]
  push_cast; congr 1; ring

theorem raise_entry {σ τ : Spin α} (h : U α σ τ ≠ 0) : mag σ = mag τ + 1 := by
  have he := congrArg (fun A : Op α => A σ τ) (zu (α := α))
  simp only [Matrix.sub_apply, Mz, diagonal_mul, mul_diagonal] at he
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ h
  push_cast
  rw [add_mul, one_mul, mul_comm (mag τ : ℂ)]
  exact sub_eq_iff_eq_add'.mp he

theorem level_shift (q : ℝ) : U α * level α q = level α (q+1) * U α := by
  ext σ τ
  rw [level, level, cut, cut, mul_diagonal, diagonal_mul]
  by_cases ha : U α σ τ = 0
  · simp [ha]
  simp only [raise_entry ha, add_left_inj, mul_comm (U α σ τ)]

theorem sector_shift (r q : ℝ) :
    U α * sector α r q = sector α r (q+1) * U α := by
  rw [sector, sector, ← mul_assoc, (sphere_U r).eq, mul_assoc, level_shift, mul_assoc]

theorem sector_levels (r : ℝ) :
    ∑ q ∈ values (mag (α := α)), sector α r q = sphere α r := by
  unfold sector level
  rw [← Finset.mul_sum, cut_sum, mul_one]

def radiiSq (α : Type) [Fintype α] [DecidableEq α] :=
  values (C_hermitian (α := α)).eigenvalues

theorem sector_spheres (q : ℝ) : ∑ r ∈ radiiSq α, sector α r q = level α q := by
  unfold sector sphere radiiSq
  rw [← Finset.sum_mul, proj_sum, one_mul]

theorem sector_level_off (r : ℝ) {q : ℝ} (h : q ∉ values (mag (α := α))) :
    sector α r q = 0 := by rw [sector, level, cut_off _ h, mul_zero]

theorem sphere_sum : ∑ r ∈ radiiSq α, sphere α r = 1 := proj_sum C_hermitian

theorem projected_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {A P : Mat ι}
    (h : A.IsHermitian) (hs : star P = P) (hi : P*P=P) :
    0 ≤ (trace (P * exp A)).re := by
  let X := exp ((1/2:ℂ) • A)
  have hx : star X = X := (h.smul (k := (1/2:ℂ)) (by simp [IsSelfAdjoint])).exp.isSelfAdjoint
  have he : X*X = exp A := by
    unfold X
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have ht : trace (P * exp A) = trace ((P*X) * star (P*X)) := by
    rw [star_mul, hs, hx, ← mul_assoc, mul_assoc P X X, he, trace_mul_cycle, hi]
  rw [ht, trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end Dyson.Core.Angular
