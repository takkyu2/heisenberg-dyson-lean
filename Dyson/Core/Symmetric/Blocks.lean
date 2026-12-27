module
public import Dyson.Core.Symmetric.Jensen

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]

variable {M : Type} [Monoid M] {I J : Finset ι} {i : ι} {f g : ι → M}
def block (I : Finset ι) (f : ι → M) := (I.toList.map f).prod

@[simp] theorem block_empty (f : ι → M) : block ∅ f = 1 := by simp [block]

theorem block_congr (he : ∀ i ∈ I, f i = g i) : block I f = block I g := by
  unfold block
  rw [List.map_congr_left (fun i hi => he i (mem_toList.mp hi))]

theorem commute_block {x : M} (h : ∀ j ∈ I, Commute x (f j)) :
    Commute x (block I f) := by
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  exact h _ (mem_toList.mp hj)

variable [DecidableEq ι]

theorem block_insert (h : ∀ a b, Commute (f a) (f b)) (hi : i ∉ I) :
    block (insert i I) f = f i * block I f := by
  have he : (insert i I).toList.Perm (i :: I.toList) := by
    rw [List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_cons.mpr
      ⟨by simpa using hi,nodup_toList _⟩)]
    simp
  have hc : List.Pairwise Commute ((insert i I).toList.map f) :=
    List.pairwise_map.mpr ((nodup_toList _).imp fun {x y} _ => h x y)
  exact (he.map f).prod_eq' hc

theorem block_mul (h : ∀ a b, Commute (f a) (f b)) (hd : Disjoint I J) :
    block (I ∪ J) f = block I f * block J f := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union,block_insert h (by simp [ha,hd.1]),ih hd.2,block_insert h ha,mul_assoc]

theorem block_prop {P : M → Prop} (h1 : P 1) (hm : ∀ a b, P a → P b → P (a*b))
    (h : ∀ i ∈ I, P (f i)) : P (block I f) := by
  unfold block
  revert h
  generalize ht : I.toList = l
  intro h
  have hh : ∀ i ∈ l, P (f i) := fun i hi => h i (mem_toList.mp (ht.symm ▸ hi))
  clear ht h
  induction l with
  | nil => exact h1
  | cons i l ih => exact hm _ _ (hh _ (by simp)) (ih (fun j hj => hh _ (by simp [hj])))

theorem block_eigen {A : ι → Op α} {F : Op α} {v : ι → ℝ}
    (he : ∀ i, F * A i = (v i:ℂ) • F) (I : Finset ι) :
    F * block I A = ((∏ i ∈ I, v i : ℝ):ℂ) • F := by
  unfold block
  rw [← prod_map_toList]
  generalize I.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,he,Matrix.smul_mul,ih,smul_smul,
      List.map_cons,List.prod_cons,Complex.ofReal_mul]

end Dyson.Core.Symmetric
