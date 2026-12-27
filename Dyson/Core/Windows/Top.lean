module
public import Dyson.Core.Windows.Axis
public import Dyson.Core.FreeEnergy.Reduction
public import Dyson.Core.Radius

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

open NormedSpace
variable {r q : ℝ}
def slice (L : ℕ) [NeZero L] (s r q : ℝ) :=
  sector (Site L) r q * exp (torusOp L s 0)

theorem ratio (L : ℕ) [NeZero L] (s r q : ℝ) :
    joint L s r q = size (slice L s r q) / trExp (torusOp L s 0) := rfl

theorem sector_gibbs (L : ℕ) [NeZero L] (s r q : ℝ) :
    Commute (exp (torusOp L s 0)) (sector (Site L) r q) := by
  rw [zero_op]
  have hu (T : Two) := (copies_gibbs (bond (L := L)) (s:ℂ) T).symm
  have hz := hu sz
  rw [copies_sz] at hz
  exact (proj_commute C_hermitian (commute_C_of_all (hu raise) (hu lower) hz) r).mul_right
    (cut_commute (d := mag) hz q)

theorem selected (hp : 0 < joint L s r q) :
    Selected (torusOp L s 0) (slice L s r q) := by
  have ha := torusOp_hermitian L s 0
  refine ⟨ha,?_,?_,?_⟩
  · change star _ = _
    rw [slice,star_mul,sector_star,Matrix.star_eq_conjTranspose,ha.exp.eq,(sector_gibbs _ _ _ _).eq]
  · rw [slice,mul_assoc _ _ (_ * _),← mul_assoc (exp _),(sector_gibbs _ _ _ _).eq,
      ← mul_assoc,← mul_assoc,sector_idem]
  · rw [ratio,lt_div_iff₀ (trExp_pos ha),zero_mul] at hp; exact hp

theorem component (hp : 0 < joint L s r q) :
    avg (slice L s r q) (Mz (Site L)) = q := by
  apply avg_eigen (selected hp).positive
  rw [slice,← (sector_gibbs L s r q).eq,mul_assoc,sector_Z,Matrix.mul_smul]

theorem longitudinal_sq (hp : 0 < joint L s r q) :
    avg (slice L s r q) ((Mz (Site L))^2) = q^2 := by
  apply avg_eigen (selected hp).positive
  rw [slice,← (sector_gibbs L s r q).eq,sq,mul_assoc,← mul_assoc (sector _ _ _),
    sector_Z,Matrix.smul_mul,sector_Z,smul_smul,Matrix.mul_smul,Complex.ofReal_pow,sq]

theorem transverse_sq (hp : 0 < joint L s r (radius r)) :
    avg (slice L s r (radius r)) (X (Site L)^2) +
      avg (slice L s r (radius r)) (Y (Site L)^2) = radius r := by
  have hh : avg (slice L s r (radius r)) (C (Site L)) = r := by
    apply avg_eigen (selected hp).positive
    rw [slice,← (sector_gibbs _ _ _ _).eq,mul_assoc,sector_C,Matrix.mul_smul]
  rw [C_eq,map_add,map_add,longitudinal_sq hp] at hh
  nlinarith [(joint_support L s r (radius r) hp.ne').2.2.1]

end Dyson.Core.Windows
