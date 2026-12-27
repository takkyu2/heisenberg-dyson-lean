module
public import Dyson.Core.Mass.Tangent

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}

def fraction (σ : Spin (Site L)) := 1/2 + mag σ / (L:ℝ)^3

theorem fraction_bounds (σ : Spin (Site L)) : 0 ≤ fraction σ ∧ fraction σ ≤ 1 := by
  have h := mag_bound σ
  rw [volume,Nat.cast_pow] at h
  have hu : mag σ / (L:ℝ)^3 ≤ 1/2 := (div_le_iff₀ (volume_pos L)).mpr
    (by linarith [(abs_le.mp h).2])
  have hl : -(1/2) ≤ mag σ / (L:ℝ)^3 := (le_div_iff₀ (volume_pos L)).mpr
    (by linarith [(abs_le.mp h).1])
  unfold fraction; constructor <;> linarith

theorem power_bound (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (k : ℕ) :
    a^k ≤ b^k + k*|a-b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : a^k * (a-b) ≤ |a-b| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg ha.1 _)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.1 ha.2))
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hb.1,
      mul_le_of_le_one_right (by positivity : 0 ≤ (k:ℝ)*|a-b|) hb.2]

def localMoment (p : Site L → ι) (k : ℕ) (σ : Spin (Site L)) :=
  ∑ i, Dyson.Core.Symmetric.count p i * ratio (cell p i) σ ^ k

theorem moment_le (p : Site L → ι) (k : ℕ) (σ : Spin (Site L)) :
    localMoment p k σ ≤ (L:ℝ)^3 := by
  conv_rhs => rw [← counts p]
  apply sum_le_sum
  intro i _
  have hr := ratio_bounds (cell p i) σ
  exact mul_le_of_le_one_right (by unfold Dyson.Core.Symmetric.count; positivity)
    (pow_le_one₀ hr.1 hr.2)

theorem centered (hp : Frame R p) (σ : Spin (Site L)) (i : ι) :
    Dyson.Core.Symmetric.count p i * |ratio (cell p i) σ - fraction σ| =
    |∑ x ∈ cell p i, centeredSpin σ x| := by
  have hi : 0 < ((cell p i).card:ℝ) := Nat.cast_pos.mpr (hp.card_pos _)
  unfold Dyson.Core.Symmetric.count
  rw [← abs_of_pos hi,← abs_mul,mul_sub,ratio,mul_div_cancel₀ _ hi.ne']
  simp only [bit_eq,centeredSpin,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    fraction]
  congr 1; ring

def bad (p : Site L → ι) (η : ℝ) (σ : Spin (Site L)) : ℝ :=
  if η*(L:ℝ)^3 < variation p σ then 1 else 0

theorem moment_point (hp : Frame R p) (hη : 0 ≤ η) (k : ℕ) (σ : Spin (Site L)) :
    localMoment p k σ ≤ (L:ℝ)^3 * (fraction σ ^ k + k*η + bad p η σ) := by
  unfold bad
  split
  · refine (moment_le p k σ).trans (le_mul_of_one_le_right (by positivity) ?_)
    have := (fraction_bounds σ).1; exact le_add_of_nonneg_left (by positivity)
  next h =>
    have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
      (power_bound (ratio_bounds (cell p i) σ) (fraction_bounds σ) k)
      (by unfold Dyson.Core.Symmetric.count; positivity : 0 ≤ Dyson.Core.Symmetric.count p i)
    simp only [mul_add,mul_left_comm (Dyson.Core.Symmetric.count p _) (k:ℝ),centered hp,
      sum_add_distrib,← Finset.sum_mul,counts,← Finset.mul_sum] at he
    unfold variation at h
    unfold localMoment; linarith [mul_le_mul_of_nonneg_left (le_of_not_gt h)
      (Nat.cast_nonneg (α := ℝ) k)]

end Dyson.Core.Mass
