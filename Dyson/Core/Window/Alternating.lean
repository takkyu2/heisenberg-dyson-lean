module
public import Dyson.Core.Symmetric.Blocks

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}

variable {M : Type} [AddCommGroup M] [Module ℝ M]
variable {f g : Finset ι → M}

def diff (f : Finset ι → M) (I : Finset ι) :=
  ∑ J ∈ I.powerset, ((-1:ℝ)^J.card) • f J

@[simp] theorem diff_empty (f : Finset ι → M) : diff f ∅ = f ∅ := by simp [diff]

theorem diff_insert (f : Finset ι → M) (hi : i ∉ I) :
    diff f (insert i I) = diff f I - diff (fun S => f (insert i S)) I := by
  rw [diff,sum_powerset_insert hi,sub_eq_add_neg,diff,diff,← Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro S hS
  rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hS h)),pow_succ',neg_one_mul,neg_smul]

theorem diff_const (x : M) (I : Finset ι) :
    diff (fun _ => x) I = if I = ∅ then x else 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => simp [diff_insert _ hi]

theorem diff_congr (he : ∀ J, J ⊆ I → f J = g J) : diff f I = diff g I :=
  sum_congr rfl fun J hJ => by rw [he J (mem_powerset.mp hJ)]

theorem diff_add (f g : Finset ι → M) (I : Finset ι) :
    diff (fun S => f S + g S) I = diff f I + diff g I := by
  simp only [diff,smul_add,sum_add_distrib]

theorem diff_sub (f g : Finset ι → M) (I : Finset ι) :
    diff (fun S => f S - g S) I = diff f I - diff g I := by
  simp only [diff,smul_sub,sum_sub_distrib]

theorem diff_diff (f : Finset ι → M) (I : Finset ι) : diff (diff f) I = f I := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i I hi ih =>
    have he : diff (fun S => diff f (insert i S)) I =
        diff (fun S => diff f S - diff (fun J => f (insert i J)) S) I :=
      diff_congr fun S hS => diff_insert _ (fun h => hi (hS h))
    rw [diff_insert _ hi,he,diff_sub,ih,ih]
    abel

theorem diff_free (f : Finset ι → M) (I T : Finset ι) :
    diff (fun S => if Disjoint S T then f S else 0) I = diff f (I \ T) := by
  have he : I.powerset.filter (fun S => Disjoint S T) = (I \ T).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,Finset.subset_sdiff]
  simp only [diff,smul_ite,smul_zero,← sum_filter,he]

end Dyson.Core.Window
