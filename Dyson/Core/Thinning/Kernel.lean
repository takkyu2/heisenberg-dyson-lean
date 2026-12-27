module
public import Dyson.Core.Thinning.Internal

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}
open Boxes
variable {R : ℕ} {p : Site L → ι} {v : Labels L R} {x y : Site L}
variable {d : ι → ℝ} {K : Reg (Site L)} {π τ : Perm (Site L)}

def free (L : ℕ) [NeZero L] (s : ℝ) := exp (s • total L)
def safeK (p : Site L → ι) (a : ℝ) (S : Finset ι) :=
  exp (a • safe (touch p) action S)

theorem free_semigroup (L : ℕ) [NeZero L] (s a : ℝ) :
    free L a * free L (s-a) = free L s := by
  rw [free,free,free,← Matrix.exp_add_of_commute _ _
    (((Commute.refl _).smul_left _).smul_right _),← add_smul,add_sub_cancel]

theorem free_pos (L : ℕ) [NeZero L] (hs : 0 ≤ s) : Good (free L s) :=
  (total_good L).heat hs

theorem safeK_le (ha : 0 ≤ a) (hs : a ≤ s) (p : Site L → ι) (S : Finset ι) :
    Below (safeK p a S * free L (s-a)) (free L s) := by
  conv_rhs => rw [← free_semigroup L s a]
  exact ((safe_le act_good S).heat (safe_good act_good S) ha).right
    (free_pos L (sub_nonneg.mpr hs))

theorem safeK_pos (ha : 0 ≤ a) (p : Site L → ι) (S : Finset ι) :
    Good (safeK p a S) := (safe_good act_good S).heat ha

theorem free_spin (L : ℕ) [NeZero L] (s : ℝ) : Induces (free L s) (exp (s • full L)) :=
  (total_induces L).heat s

theorem safeK_spin (p : Site L → ι) (a : ℝ) (S : Finset ι) :
    Induces (safeK p a S) (emptySpin p a S) := by
  apply Induces.heat
  have he : full L - missing (touch p) spin S =
      ∑ e, (if Disjoint S (touch p e) then spin e else 0) := by
    rw [full,missing,near,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : Disjoint S (touch p e) <;> simp [h]
  rw [he]
  apply Induces.sum
  intro e _
  unfold allow
  split; exact act_induces _; exact Induces.zero

theorem free_symmetric (L : ℕ) [NeZero L] (s : ℝ) : (free L s)ᵀ = free L s := by
  rw [free,← Matrix.exp_transpose,Matrix.transpose_smul]
  have he : (total L)ᵀ = total L := by
    rw [total,Matrix.transpose_sum]
    apply sum_congr rfl
    intro e _
    ext x y
    have h : y = Window.swap e * x ↔ x = Window.swap e * y := by
      rw [← inv_mul_eq_iff_eq_mul,Window.swap,Equiv.swap_inv,eq_comm]
    simp only [action,Matrix.transpose_apply,shift_apply,h]
  rw [he]

theorem free_prior (L : ℕ) [NeZero L] (s : ℝ) (π : Perm (Site L)) :
    vacuum (Edge L) s * free L s π 1 = priorPerm L s π := by
  have he : total L = ∑ e : Edge L, swapP Prod.fst tip e := by
    simp only [total,action,Window.swap,shift_pulse,swapP]
  rw [priorPerm,evolve,exp_generator,← he,Matrix.smul_apply,smul_eq_mul]
  change _ = _ * free L s 1 π
  conv_rhs => rw [← free_symmetric L s,Matrix.transpose_apply]

end Dyson.Core.Thinning
