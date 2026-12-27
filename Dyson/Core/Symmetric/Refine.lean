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
open Boxes
variable [DecidableEq ι] {p : Site L → ι} {R : ℕ} {G : Op (Site L)}

variable {X : ι → Op α} {A B G : Op α}

theorem sphere_inv (α : Type) [Fintype α] [DecidableEq α] (r : ℝ) :
    invariant (sphere α r) := by
  intro T
  have he : T = T true false • raise + T false true • Angular.lower +
      (T true true - T false false) • sz + ((T true true + T false false)/2) • (1 : Two) := by
    ext i j; cases i <;> cases j <;> norm_num [raise,Angular.lower,sz,charge,Matrix.one_apply] <;> ring
  have hi : copies α (1 : Two) = (Fintype.card α:ℂ) • (1 : Op α) := by
    simp only [copies,map_one,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  rw [he,copies_add,copies_add,copies_add,copies_smul,copies_smul,copies_smul,copies_smul,
    copies_sz,hi]
  exact ((((sphere_U r).symm.smul_right _).add_right ((sphere_D r).symm.smul_right _)).add_right
    ((proj_commute C_hermitian C_commute_Z.symm r).symm.smul_right _)).add_right
    (((Commute.one_right _).smul_right _).smul_right _)

theorem proj_part (ha : A.IsHermitian) (i : Spin α) :
    Part (proj ha (ha.eigenvalues i)) := by
  refine ⟨proj_star _ _,proj_idem _ _,?_⟩
  rw [size,proj,trace_change,Matrix.trace,Complex.re_sum]
  apply sum_pos' _ ⟨i,mem_univ _,by simp [Quantum.cut]⟩
  intro j _
  simp [Quantum.cut]
  split <;> norm_num

theorem refine_part (hg : Part G) (hv : invariant G)
    (hx : ∀ i, (X i).IsHermitian) (hy : ∀ i, invariant (X i))
    (hc : ∀ i j, Commute (X i) (X j)) (he : ∀ i, Commute G (X i)) (I : Finset ι) :
    ∃ (B : Op α) (u : ι → ℝ), Part B ∧ invariant B ∧ B*G = B ∧
      (∀ i, Commute B (X i)) ∧ (∀ i ∈ I, B*X i = (u i:ℂ) • B) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨G,fun _ => 0,hg,hv,hg.idem,he,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨B,u,hb,hw,hg',ha,hu⟩ := ih
    obtain ⟨t,ht⟩ := hb.choose (hx i) (ha i)
    let P := proj (hx i) t
    refine ⟨P*B,Function.update u i t,ht,((hy i).proj (hx i) t).mul hw,
      by rw [mul_assoc,hg'],fun j =>
        (proj_commute (hx i) (hc j i) t).symm.mul_left (ha j),?_⟩
    intro j hj
    by_cases hj' : j=i
    · subst j
      rw [Function.update_self,mul_assoc,(ha i).eq,← mul_assoc,show P*X i =
        (t:ℂ) • P from proj_eigen _ _,Matrix.smul_mul]
    · rw [Function.update_of_ne hj',mul_assoc,hu j ((mem_insert.mp hj).resolve_left hj'),
        Matrix.mul_smul]

theorem boxes_disjoint (p : Site L → ι) (k : ℕ) (i j : ι) :
    Commute (boxes p k i) (boxes p k j) := by
  by_cases h : i = j
  · rw [h]
  exact Q_disjoint (Finset.disjoint_left.mpr (fun x hx hy =>
    h (((cell_iff p i x).mp hx).symm.trans ((cell_iff p j x).mp hy)))) _

end Dyson.Core.Symmetric
