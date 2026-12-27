module
public import Dyson.Core.Symmetric.Rep
public import Dyson.Core.MeasureSpin.Basis
public import Dyson.Core.Transverse

@[expose] public section
noncomputable section
namespace Dyson.Core.Vector
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter NormedSpace Pin
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P A B H F : Op α} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J : ℝ}


def ad (A B : Op α) := A*B - B*A
theorem ad_prod (A B T : Op α) : ad A (B*T) = ad A B * T + B * ad A T := by
  unfold ad; noncomm_ring
theorem ad_add (A B T : Op α) : ad A (B+T) = ad A B + ad A T := by
  unfold ad; noncomm_ring
theorem ad_neg (A B : Op α) : ad A (-B) = -ad A B := by
  unfold ad; noncomm_ring
theorem ad_zero (ha : Commute A B) : ad A B = 0 := sub_eq_zero.mpr ha.eq

theorem ad_spin (f : α → ℝ) (A B : Two) :
    ad (copies α A) (weightedSpin f B) = weightedSpin f (A*B-B*A) := by
  rw [ad,weightedSpin,weightedSpin,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,copies,Finset.sum_mul,Finset.mul_sum,
    ← sum_sub_distrib,Fintype.sum_eq_single i]
  · rw [map_sub,map_mul,map_mul]
  intro j hj
  rw [(place_commute hj A B).eq,sub_self]

def R (f : α → ℝ) := weightedSpin f raise
def N (f : α → ℝ) := weightedSpin f lower
def Z (f : α → ℝ) := weightedSpin f pauliZ
def Wt (f : α → ℝ) := weightedSpin f pauliY
def pairT (f : α → ℝ) := R f * N f + N f * R f
def full (f : α → ℝ) := Z f * Z f + (pairT f + pairT f)

theorem spin_add (A B : Two) : weightedSpin f (A+B) = weightedSpin f A + weightedSpin f B := by
  simp only [weightedSpin,map_add,smul_add,Finset.sum_add_distrib]
theorem spin_neg (A : Two) : weightedSpin f (-A) = -weightedSpin f A := by
  simp only [weightedSpin,map_neg,smul_neg,Finset.sum_neg_distrib]

theorem ad_uR : ad (U α) (R f) = 0 := by
  rw [U,R,ad_spin,sub_self]; simp [weightedSpin]
theorem ad_uN : ad (U α) (N f) = Z f := by
  rw [U,N,Z,ad_spin,local_ud,show sz+sz = pauliZ by
    ext i j; cases i <;> cases j <;> norm_num [sz,pauliZ,diagonal_apply,charge]]
theorem ad_uZ : ad (U α) (Z f) = -(R f+R f) := by
  rw [U,Z,R,ad_spin,show raise*pauliZ-pauliZ*raise = -(raise+raise) by
    ext i j; cases i <;> cases j <;> norm_num [raise,pauliZ,charge],spin_neg,spin_add]
theorem ad_dR : ad (D α) (R f) = -Z f := by
  rw [D,R,Z,ad_spin,show lower*raise-raise*lower = -pauliZ by
    ext i j; cases i <;> cases j <;> norm_num [raise,lower,Matrix.mul_apply,pauliZ,
      diagonal_apply,charge],spin_neg]
theorem ad_dZ : ad (D α) (Z f) = N f+N f := by
  rw [D,Z,N,ad_spin,show lower*pauliZ-pauliZ*lower = lower+lower by
    ext i j; cases i <;> cases j <;> norm_num [lower,pauliZ,charge],spin_add]
theorem ad_zR : ad (Mz α) (R f) = R f := by rw [← copies_sz,R,ad_spin,local_zu]
theorem ad_zN : ad (Mz α) (N f) = -N f := by
  rw [← copies_sz,N,ad_spin,show sz*lower-lower*sz = -lower by
    ext i j; cases i <;> cases j <;> norm_num [lower,sz,charge],spin_neg]

theorem full_comm (f : α → ℝ) : Commute (U α) (full f) := by
  apply sub_eq_zero.mp
  change ad _ _ = _
  simp only [full,pairT,ad_add,ad_prod,ad_uR,ad_uN,ad_uZ]
  noncomm_ring

theorem double_ad (f : α → ℝ) :
    ad (D α) (ad (U α) (Z f*Z f)) =
      (Z f*Z f + Z f*Z f + Z f*Z f + Z f*Z f) -
      (pairT f + pairT f + pairT f + pairT f) := by
  simp only [pairT,ad_add,ad_prod,ad_uZ,ad_neg,ad_dZ,ad_dR]
  noncomm_ring

end Dyson.Core.Vector
