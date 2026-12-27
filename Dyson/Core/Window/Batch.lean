module
public import Dyson.Core.Window.Alternating

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}

variable {M : Type} [AddCommGroup M] [Module ℝ M] {S : Finset ι}

def batch (f : Finset ι → M) (I S : Finset ι) :=
  diff (fun T => f (T ∪ S)) (I \ S)

theorem batch_miss (f : Finset ι → M) (hi : i ∉ I) (hs : S ⊆ I) :
    batch f (insert i I) S = batch f I S - batch (fun A => f (insert i A)) I S := by
  have he : insert i I \ S = insert i (I \ S) := by
    ext j; simp; have hh : i ∉ S := fun h => hi (hs h); grind
  rw [batch,he,diff_insert _ (by simp [hi])]
  simp only [insert_union,batch]

theorem batch_hit (f : Finset ι → M) (hi : i ∉ I) (S : Finset ι) :
    batch f (insert i I) (insert i S) = batch (fun A => f (insert i A)) I S := by
  have he : insert i I \ insert i S = I \ S := by ext j; simp; grind
  simp only [batch,he,union_insert]

theorem batch_total (f : Finset ι → M) (I : Finset ι) :
    ∑ S ∈ I.powerset, batch f I S = f ∅ := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [batch]
  | @insert i I hi ih =>
    rw [sum_powerset_insert hi,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) (ih f)
    intro S hS
    rw [batch_miss f hi (mem_powerset.mp hS),batch_hit f hi,sub_add_cancel]

theorem batch_first (f : Finset ι → M) (hi : i ∈ I) :
    (∑ S ∈ I.powerset, if i ∈ S then batch f I S else 0) = f {i} := by
  generalize he : I.erase i = T
  have hn : i ∉ T := by simp [← he]
  rw [show I = insert i T by rw [← he,insert_erase hi],sum_powerset_insert hn]
  rw [sum_eq_zero (s := T.powerset) (fun S hS =>
    ite_eq_right (show i ∉ S from fun h => hn (mem_powerset.mp hS h))),zero_add]
  simp only [mem_insert_self,↓reduceIte,batch_hit _ hn,batch_total,insert_empty_eq]

def scaleSet (d : ι → ℝ) (f : Finset ι → M) (S : Finset ι) :=
  (∏ i ∈ S, d i) • f S

theorem scaled_insert (d : ι → ℝ) (f : Finset ι → M) (hi : i ∉ I) :
    diff (scaleSet d f) (insert i I) = diff (scaleSet d f) I -
      d i • diff (scaleSet d (fun A => f (insert i A))) I := by
  rw [diff_insert _ hi,diff,diff,diff,Finset.smul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have hs : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  simp only [scaleSet,prod_insert hs,smul_smul,mul_left_comm ((-1:ℝ)^S.card) (d i)]

theorem batch_prod (f : Finset ι → M) (d : ι → ℝ) (I : Finset ι) :
    (∑ S ∈ I.powerset, (∏ i ∈ S, (1 - d i)) • batch f I S) = diff (scaleSet d f) I := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [batch,scaleSet]
  | @insert i I hi ih =>
    rw [sum_powerset_insert hi,← sum_add_distrib,scaled_insert _ _ hi,← ih,← ih,Finset.smul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hs : i ∉ S := fun h => hi (mem_powerset.mp hS h)
    rw [batch_miss f hi (mem_powerset.mp hS),batch_hit f hi,prod_insert hs]
    module

end Dyson.Core.Window
