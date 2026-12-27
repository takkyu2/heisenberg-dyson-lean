module
public import Dyson.Core.Squares.Cone

@[expose] public section
noncomputable section
namespace Dyson.Core.Squares
open Finset Matrix Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {b s a ε t : ℝ}

variable {u v w : Point}

def diff (u v : Point) : Ham := quadratic sz (atom u-atom v)
def stride (i : Fin 3) : Point := Pi.single i 1
def leg (T : Two) (i : Fin 3) := quadratic T (atom 0-atom (stride i))
def energy (T : Two) := ∑ i, leg T i

theorem stride_proj (L : ℕ) (i : Fin 3) :
    Geometry.proj L (stride i) = unitStep L i := by
  funext j; by_cases h : j=i <;> simp [h,Geometry.proj,stride,unitStep]

theorem leg_eq (T : Two) (i : Fin 3) (n : Size) :
    leg T i n = ∑ x : Site n.val, (place x T - place (x+unitStep n.val i) T)^2 := by
  simp only [leg,quadratic,map_sub,field_atom,map_zero,add_zero,stride_proj]

theorem atom_move (u : Point) (i : Fin 3) :
    diff u (u+stride i) = leg sz i := by
  funext n
  rw [leg_eq,← Equiv.sum_comp (Equiv.addRight (Geometry.proj n.val u))]
  simp only [diff,quadratic,map_sub,field_atom,map_add,stride_proj,Equiv.coe_addRight,add_assoc]

theorem diff_swap (u v : Point) : diff u v = diff v u := by
  funext n
  simp only [diff,quadratic,map_sub]
  exact sum_congr rfl fun i _ => by rw [← neg_sub,neg_sq]

theorem leg_of_step (h : step u v) : ∃ i, diff u v = leg sz i := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,?_⟩
  rcases he with he|he
  · have ht : v = u+stride i := by
      funext j; by_cases hj : j=i
      · subst j; simp [stride,← he]
      simp [hi _ hj,stride,hj]
    rw [ht,atom_move]
  have ht : u = v+stride i := by
    funext j; by_cases hj : j=i
    · subst j; simp [stride,← he]
    simp [hi _ hj,stride,hj]
  rw [diff_swap,ht,atom_move]

theorem negative (p : Mask) (hp : weight p = 0) : Cone (-quadratic sz p) := by
  simpa only [axis,sign,neg_smul,one_smul] using Cone.single .z p hp

theorem negative_leg (i : Fin 3) : Cone (-leg sz i) :=
  negative _ (by simp)

theorem unused : Cone (-energy sz) := by
  rw [energy,← sum_neg_distrib]
  exact Cone.sum _ _ fun i _ => negative_leg i

theorem one_step (h : step u v) : Cone (diff u v - energy sz) := by
  obtain ⟨i,hi⟩ := leg_of_step h
  rw [hi,energy,← add_sum_erase _ _ (mem_univ i),sub_add_cancel_left,← sum_neg_distrib]
  exact Cone.sum _ _ fun j _ => negative_leg j

theorem join (u w v : Point) :
    Cone (diff u v - ((2:ℝ) • diff u w + (2:ℝ) • diff w v)) := by
  apply (negative ((atom u-atom w)-(atom w-atom v)) (by simp)).same
  intro n
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,diff,quadratic,
    map_sub,← Finset.sum_neg_distrib,Finset.smul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [two_smul ℝ,two_smul ℝ]
  noncomm_ring

end Dyson.Core.Squares
