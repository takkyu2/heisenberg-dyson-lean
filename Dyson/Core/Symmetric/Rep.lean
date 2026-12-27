module
public import Dyson.Core.Symmetric.Local

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]

def rep (π : Equiv.Perm α) := transport 0 (plain π)
theorem rep_apply (π : Equiv.Perm α) (σ ρ : Spin α) :
    rep π σ ρ = if σ = paint (plain π) ρ then 1 else 0 := by simp [rep]

@[simp] theorem rep_one : rep (1:Equiv.Perm α) = 1 := by
  exact transport_idle 0

theorem rep_mul (π τ : Equiv.Perm α) : rep (π * τ) = rep π * rep τ := by
  rw [rep,rep,rep,← transport_follow]
  ext; simp only [transport_apply,zero_mul,Complex.exp_zero]; rfl

theorem rep_inv (π : Equiv.Perm α) : rep π⁻¹ = star (rep π) := by
  ext i j
  have he : i = paint (plain π⁻¹) j ↔ j = paint (plain π) i := by
    constructor
    · rintro rfl; ext k; simp [paint,plain,show (π⁻¹).symm = π by rfl]
    · rintro rfl; ext k; simp [paint,plain,show (π⁻¹).symm = π by rfl]
  simp [Matrix.star_apply,rep_apply,he]

theorem rep_unitary (π : Equiv.Perm α) : rep π ∈ unitaryGroup (Spin α) ℂ := by
  rw [mem_unitaryGroup_iff,← rep_inv,← rep_mul,mul_inv_cancel,rep_one]

theorem rep_trace (π : Equiv.Perm α) : trace (rep π) = (HalfPlane.factor π ∅:ℂ) := by
  rw [rep,trace_zero]
  simp [HalfPlane.factor,available]

def invariant (A : Op α) := ∀ T : Two, Commute A (Quantum.copies α T)

theorem rep_invnt (π : Equiv.Perm α) : invariant (rep π) := fun T =>
  (copies_transport (plain π) T).symm

theorem rep_disjoint (F : Local P) (G : Local D) (hd : Disjoint P D) : Commute (rep F.val) (rep G.val) := by
  rw [Commute,SemiconjBy,← rep_mul,← rep_mul]
  congr 1
  ext i
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  by_cases hi : i ∈ P
  · rw [outside G (Finset.disjoint_left.mp hd hi),outside G
      (Finset.disjoint_left.mp hd ((belongs F i).mpr hi))]
  · rw [outside F hi]
    by_cases hj : i ∈ D
    · rw [outside F (Finset.disjoint_right.mp hd ((belongs G i).mpr hj))]
    · rw [outside G hj,outside F hi]

end Dyson.Core.Symmetric
