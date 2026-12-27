module
public import Dyson.Core.Thinning.Avoid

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
variable {V : ι → M α} {g f : Finset ι → Finset ι → M α}

def rest (Y : ι → M α) (g : Finset ι → Finset ι → M α) (I S T : Finset ι) :=
  Window.diff (fun J => block J Y * g (J ∪ S) T) I

theorem rest_insert (hc : ∀ i j, Commute (Y i) (Y j)) (hi : i ∉ I)
    (g : Finset ι → Finset ι → M α) (S T : Finset ι) :
    rest Y g (insert i I) S T = rest Y g I S T - Y i * rest Y g I (insert i S) T := by
  rw [rest,diff_insert _ hi,rest,rest,Window.diff,Window.diff,Window.diff,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro J hJ
  simp only [block_insert hc (show i ∉ J from fun h => hi (mem_powerset.mp hJ h)),
    insert_union,union_insert,mul_assoc,Matrix.mul_smul]

structure Extract (Y V : ι → M α) (g : Finset ι → Finset ι → M α) : Prop where
  good : ∀ S T, Good (g S T)
  commute : ∀ i j, Commute (Y i) (Y j)
  split : ∀ S T i, i ∉ S → i ∉ T → g S T = g S (insert i T) + V i * g (insert i S) T
  far : ∀ i j, i ≠ j → Commute (V i) (Y j)
  dom : ∀ i, Below (Y i) (V i)

theorem Extract.peel (h : Extract Y V g) (hi : i ∉ I) (hs : i ∉ S) (ht : i ∉ T) :
    rest Y g I S T = rest Y g I S (insert i T) + V i * rest Y g I (insert i S) T := by
  simp only [rest,Window.diff,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro J hJ
  have hj : i ∉ J := fun h => hi (mem_powerset.mp hJ h)
  have hc : Commute (V i) (block J Y) :=
    commute_block fun j he => h.far _ _ (ne_of_mem_of_not_mem he hj).symm
  rw [h.split _ _ i (by simp [hj,hs]) ht,mul_add,smul_add,← mul_assoc,← hc.eq,
    mul_assoc,Matrix.mul_smul,union_insert]

theorem Extract.positive (h : Extract Y V g) (hs : Disjoint I S) (ht : Disjoint I T) :
    Good (rest Y g I S T) := by
  induction I using Finset.induction_on generalizing S T with
  | empty => simpa only [rest,diff_empty,block_empty,one_mul,empty_union] using h.good S T
  | @insert i I hi ih =>
    rw [disjoint_insert_left] at hs ht
    rw [rest_insert h.commute hi,h.peel hi hs.1 ht.1,add_sub_assoc,← sub_mul]
    exact (ih hs.2 (disjoint_insert_right.mpr ⟨hi,ht.2⟩)).add
      ((h.dom i).diff.mul (ih (disjoint_insert_right.mpr ⟨hi,hs.2⟩) ht.2))

def stamp (Y : ι → M α) (g : Finset ι → Finset ι → M α) (S : Finset ι) :=
  block S Y * g S ∅

theorem Extract.batch (h : Extract Y V g) (hy : ∀ i, Good (Y i)) (I S : Finset ι) :
    Good (Window.batch (stamp Y g) I S) := by
  have he : Window.batch (stamp Y g) I S = block S Y * rest Y g (I \ S) S ∅ := by
    rw [Window.batch,rest,Window.diff,Window.diff,Finset.mul_sum]
    apply sum_congr rfl
    intro J hJ
    have hd := (subset_sdiff.mp (mem_powerset.mp hJ)).2
    dsimp only [stamp]
    rw [block_mul h.commute hd,(commute_block (I := S) (f := Y) (fun j _ =>
      (commute_block (I := J) (f := Y) (fun k _ => h.commute j k)).symm)).eq,
      mul_assoc,Matrix.mul_smul]
  rw [he]
  exact (Good.prod (fun i _ => hy i)).mul (h.positive sdiff_disjoint (disjoint_empty_right _))

end Dyson.Core.Thinning
