module
public import Dyson.Core.Vector.Algebra

@[expose] public section
noncomputable section
namespace Dyson.Core.Vector
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Pin
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P A B H F : Op α} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J : ℝ}


local notation "C₀" => Angular.C α
local notation "M₀" => Mz α
local notation "U₀" => U α
local notation "D₀" => D α

theorem ad_C (B : Op α) :
    ad C₀ B = ad D₀ (ad U₀ B) + ad U₀ B * D₀ + ad D₀ B * U₀ +
      ad M₀ (ad M₀ B) + 2 * ad M₀ B * M₀ + ad M₀ B := by
  unfold Angular.C ad; noncomm_ring

theorem ad_CZ : ad C₀ (Z f) = 2*Z f - 2*R f * D₀ + 2*N f * U₀ := by
  have he : ad M₀ (Z f) = 0 := by
    rw [← copies_sz,Z,ad_spin,show sz*pauliZ-pauliZ*sz = 0 by
      rw [pauliZ,sz,diagonal_mul_diagonal,diagonal_mul_diagonal,sub_eq_zero]
      congr 1
      exact funext fun _ => mul_comm _ _]
    simp [weightedSpin]
  rw [ad_C,ad_uZ,ad_neg,ad_add,ad_dR,ad_dZ,he,show ad M₀ 0 = 0 by simp [ad]]
  noncomm_ring

theorem ad_CR : ad C₀ (R f) = 2*R f + 2*R f*M₀ - Z f*U₀ := by
  rw [ad_C,ad_uR,ad_dR,ad_zR,ad_zR,show ad D₀ 0 = 0 by simp [ad]]
  noncomm_ring

theorem ad_CN : ad C₀ (N f) = 2*N f - 2*N f*M₀ + Z f*D₀ := by
  have he : ad D₀ (N f) = 0 := by rw [D,N,ad_spin,sub_self]; simp [weightedSpin]
  rw [ad_C,ad_uN,he,ad_dZ,ad_zN,ad_neg,ad_zN]
  noncomm_ring

theorem ad_right (A : Op α) (he : Commute C₀ B) : ad C₀ (A*B) = ad C₀ A * B := by
  rw [ad_prod,ad_zero he,mul_zero,add_zero]

theorem ad_two (B : Op α) : ad C₀ (2 * B) = 2 * ad C₀ B := by
  unfold ad; noncomm_ring
theorem ad_sub (A B : Op α) : ad C₀ (A-B) = ad C₀ A - ad C₀ B := by
  unfold ad; noncomm_ring

theorem ad_CRD : ad C₀ (R f * D₀) = 2*(R f * D₀)*M₀ - Z f*(C₀ - M₀*M₀ + M₀) := by
  have hd := sub_eq_iff_eq_add.mp (zd (α := α))
  rw [ad_right _ C_commute_D,ad_CR,← ud_eq, mul_assoc 2 (R f * D₀), mul_assoc (R f),hd]
  noncomm_ring

theorem ad_CNU : ad C₀ (N f * U₀) = -2*(N f * U₀)*M₀ + Z f*(C₀ - M₀*M₀ - M₀) := by
  have hu := sub_eq_iff_eq_add.mp (zu (α := α))
  rw [ad_right _ C_commute_U,ad_CN,← du_eq, add_mul,sub_mul,mul_assoc _ M₀,hu]
  noncomm_ring

theorem ad_CZ' : ad C₀ (Z f) = 2*Z f - 2*(R f * D₀) + 2*(N f * U₀) := by
  rw [ad_CZ]; noncomm_ring

theorem ad_CZ₂ :
    ad C₀ (ad C₀ (Z f)) = 2*ad C₀ (Z f) + 4*(Z f*C₀) -
      4*(Z f*M₀*M₀) - 4*(R f*D₀*M₀ + N f*U₀*M₀) := by
  conv => lhs; arg 2; rw [ad_CZ']
  rw [ad_add,ad_sub,ad_two,ad_two,ad_two,ad_CRD,ad_CNU]
  noncomm_ring

theorem ad_four (B : Op α) : ad C₀ (4 * B) = 4 * ad C₀ B := by unfold ad; noncomm_ring

theorem ad_CZ₃ :
    ad C₀ (ad C₀ (ad C₀ (Z f))) =
      2*ad C₀ (ad C₀ (Z f)) + 4*(ad C₀ (Z f)*C₀) := by
  conv => lhs; arg 2; rw [ad_CZ₂]
  rw [ad_sub,ad_sub,ad_add,ad_two,ad_four,ad_four,ad_four,ad_add,ad_right _ (Commute.refl _),
    ad_right _ C_commute_Z,ad_right _ C_commute_Z,ad_right _ C_commute_Z,ad_right _ C_commute_Z,
    ad_CRD,ad_CNU,ad_CZ]
  noncomm_ring

end Dyson.Core.Vector
