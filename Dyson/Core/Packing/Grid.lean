module
public import Dyson.Core.Packing.Comparison
public import Dyson.Core.Boxes.Slice

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}

open Boxes

def liftPoint (L : ℕ) (i : Site R) : Site L := fun k => ((i k).val:ZMod L)

def start (i : Labels L R) : Site L := fun k => (((i k).val * R : ℕ):ZMod L)

omit [NeZero L] in
theorem inner_eq (k : Labels L R) (i : Site R) :
    start k + liftPoint L i = Boxes.inner k (fun j => digits R (i j)) := by
  funext j; simp [start,liftPoint,Boxes.inner,digits]

theorem grid_inj (h : R ≤ L) (x : Site L) :
    Function.Injective (fun p : Labels L R × Site R => x + start p.1 + liftPoint L p.2) := by
  rintro ⟨k,i⟩ ⟨k',i'⟩ he
  simp only [add_assoc,inner_eq,add_right_inj] at he
  have hh := congrArg (label (NeZero.pos R) h) he
  rw [label_inner,label_inner] at hh
  subst k'
  have ht := inner_inj k he
  exact Prod.ext rfl (funext fun j => (digits R).injective (congrFun ht j))

def grid (h : R ≤ L) (x : Site L) : Labels L R × Site R ↪ Site L :=
  ⟨_,grid_inj h x⟩

def edgeGrid (h : R ≤ L) (x : Site L) : Labels L R × Edge R ↪ Edge L :=
  ⟨fun p => (grid h x (p.1,p.2.1),p.2.2),by
    rintro ⟨k,i,j⟩ ⟨k',i',j'⟩ he
    simpa [Prod.ext_iff,and_assoc] using he⟩

theorem internal (h : R ≤ L) (x : Site L) (p : Labels L R × Edge R) (hp : p.2.1 p.2.2 ≠ -1) :
    tip (edgeGrid h x p) = grid h x (p.1,tip p.2) := by
  change (x+start p.1 + liftPoint L p.2.1)+unitStep L p.2.2 =
      x+start p.1 + liftPoint L (tip p.2)
  rw [add_assoc]
  congr 1
  funext i
  by_cases hi : i = p.2.2
  · subst i
    simp only [liftPoint,tip,Pi.add_apply,unitStep,Pi.single_eq_same,next_val hp,Nat.cast_add,
      Nat.cast_one]
  simp [liftPoint,tip,unitStep,hi]

theorem labels_card (L R : ℕ) : Fintype.card (Labels L R) = (L/R)^3 := by
  simp [Labels]

theorem boundary (L R : ℕ) [NeZero R] :
    (∑ p : Labels L R × Edge R, if p.2.1 p.2.2 = -1 then (1:ℝ) else 0) =
      (↑(L/R:ℕ):ℝ)^3 * 3 * (R:ℝ)^2 := by
  have ht (k : Fin 3) : (∑ i : Site R, if i k = -1 then (1:ℝ) else 0) = (R:ℝ)^2 :=
    by exact_mod_cast plane_size R k
  rw [Fintype.sum_prod_type]
  change (∑ _ : Labels L R, ∑ p : Edge R, if p.1 p.2 = -1 then (1:ℝ) else 0) = _
  rw [sum_const,card_univ,labels_card,nsmul_eq_mul,Fintype.sum_prod_type]
  change _ * (∑ i : Site R, ∑ j : Fin 3, if i j = -1 then (1:ℝ) else 0) = _
  rw [sum_comm]
  simp only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

end Dyson.Core.Packing
