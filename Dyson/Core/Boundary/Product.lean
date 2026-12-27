module
public import Dyson.Core.Boundary.Weighted

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ ι κ ξ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ξ] [DecidableEq ξ] {n m k : ℕ} {s h p : ℝ}

def join (e : α ⊕ β ≃ γ) (a : Equiv.Perm α) (b : Equiv.Perm β) : Equiv.Perm γ :=
  (e.symm.trans (Equiv.sumCongr a b)).trans e

@[simp] theorem join_left (e : α ⊕ β ≃ γ) (a : Equiv.Perm α) (b : Equiv.Perm β) (x : α) :
    join e a b (e (.inl x)) = e (.inl (a x)) := by simp [join]

@[simp] theorem join_right (e : α ⊕ β ≃ γ) (a : Equiv.Perm α) (b : Equiv.Perm β) (x : β) :
    join e a b (e (.inr x)) = e (.inr (b x)) := by simp [join]

@[simp] theorem join_one (e : α ⊕ β ≃ γ) : join e 1 1 = 1 := by
  ext z : 1
  obtain ⟨x|y,rfl⟩ := e.surjective z <;> simp

theorem join_mul (e : α ⊕ β ≃ γ) (a c : Equiv.Perm α) (b d : Equiv.Perm β) :
    join e a b * join e c d = join e (a*c) (b*d) := by
  ext z : 1
  obtain ⟨x|y,rfl⟩ := e.surjective z <;> simp

def joinSet (e : α ⊕ β ≃ γ) : Finset α × Finset β ≃ Finset γ :=
  Finset.sumEquiv.toEquiv.symm.trans (Equiv.finsetCongr e)

theorem split_fixed (e : α ⊕ β ≃ γ) (a : Equiv.Perm α) (b : Equiv.Perm β)
    (U : Finset α) (V : Finset β) :
    (joinSet e (U,V)).image (join e a b) = joinSet e (U,V) ↔
      U.image a = U ∧ V.image b = V := by
  rw [fixed_iff,fixed_iff,fixed_iff]
  change (∀ x, (join e a b x ∈ (U.disjSum V).map e.toEmbedding ↔
    x ∈ (U.disjSum V).map e.toEmbedding)) ↔ _
  rw [e.surjective.forall]
  simp [Sum.forall]

theorem phase_join (e : α ⊕ β ≃ γ) (a : Equiv.Perm α) (b : Equiv.Perm β) (h : ℝ) :
    phase h (join e a b) = phase h a * phase h b := by
  unfold phase Z
  rw [← Equiv.sum_comp (joinSet e),Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun U _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun V _ => ?_
  simp only [split_fixed]
  have hc : (joinSet e (U,V)).card = U.card+V.card := by
    change ((U.disjSum V).map e.toEmbedding).card = _
    rw [card_map,card_disjSum]
  simp only [pay,prod_const,hc,pow_add]
  split_ifs <;> simp_all

end Dyson.Core.Boundary
