module
public import Dyson.Core.Stable.SoftReturn
public import Dyson.Core.Magnetization

/-! Disintegrate the soft seam by spin configurations. An uncut
cycle has two colours, a cut cycle only the up colour. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def down (σ : Spin α) := univ.filter fun i => σ i = false

def asSpin (U : Finset α) : Spin α := fun i => if i ∈ U then false else true

def spinSets (α : Type) [Fintype α] [DecidableEq α] : Spin α ≃ Finset α where
  toFun := down
  invFun := asSpin
  left_inv σ := by funext i; cases he : σ i <;> simp [down,asSpin,he]
  right_inv U := by ext i; simp [down,asSpin]

omit [DecidableEq α] in
theorem mag_down (σ : Spin α) : mag σ = Fintype.card α / (2:ℝ) - (down σ).card := by
  have he (i : α) : charge (σ i) = 1 - 2 * (if σ i = false then (1:ℝ) else 0) := by
    cases σ i <;> norm_num [charge]
  rw [mag]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    sum_const,card_univ,nsmul_eq_mul,down]
  ring

theorem agrees_spin (π : Equiv.Perm α) (P : Finset α) (σ : Spin α) :
    Agrees P ∅ (π,down σ) ↔ Disjoint P (down σ) ∧ paint (plain π) σ = σ := by
  rw [avoids_iff,Finset.disjoint_left]
  refine and_congr_right fun _ => ?_
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [down,mem_filter,mem_univ,true_and,paint,plain]
  cases σ i <;> cases σ (π.symm i) <;> simp

theorem spin_factor (π : Equiv.Perm α) (P : Finset α) :
    factor π P =
      ∑ σ : Spin α, if Disjoint P (down σ) ∧ paint (plain π) σ = σ then (1:ℝ) else 0 := by
  have he : (∑ U, if Agrees P ∅ (π,U) then (1:ℝ) else 0) = factor π P := by
    rw [← Finset.sum_filter,Finset.sum_const,avoids_card]
    simp [factor]
  rw [← he,← Equiv.sum_comp (spinSets α) (fun U => if Agrees P ∅ (π,U) then (1:ℝ) else 0)]
  exact sum_congr rfl fun σ _ => by simp [spinSets,agrees_spin]

theorem soft_factor (z : ℝ) (π : Equiv.Perm α) (P : Finset α) :
    (∑ S : Finset α, draw z univ S * factor π (P ∪ S)) =
      ∑ σ : Spin α, if Disjoint P (down σ) ∧ paint (plain π) σ = σ
        then z^(down σ).card else 0 := by
  simp only [spin_factor, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases he : Disjoint P (down σ) ∧ paint (plain π) σ = σ
  · simpa [disjoint_union_left, he.1,he.2] using draw_avoid z (univ : Finset α) (down σ)
  · rw [ite_eq_right he]
    refine sum_eq_zero fun S _ => ?_
    simp only [disjoint_union_left]
    rw [ite_eq_right (fun hh => he ⟨hh.1.1,hh.2⟩),mul_zero]

theorem soft_spin (z : ℝ) (w : Equiv.Perm α → ℝ) (P : Finset α) :
    softTotal z w P =
      ∑ σ : Spin α, if Disjoint P (down σ) then
        (∑ π, if paint (plain π) σ = σ then w π else 0) * z^(down σ).card else 0 := by
  rw [softTotal,Fintype.sum_prod_type, Finset.sum_comm]
  have he (π : Equiv.Perm α) :
      (∑ S, softWeight z w P (S,π)) =
      ∑ σ : Spin α, if Disjoint P (down σ) ∧ paint (plain π) σ = σ then
        w π * z^(down σ).card else 0 := by
    simp only [softWeight,mul_left_comm _ (w π)]
    rw [← Finset.mul_sum,soft_factor,Finset.mul_sum]
    simp only [mul_ite,mul_zero]
  simp only [he]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hd : Disjoint P (down σ) <;> simp [hd,Finset.sum_mul,ite_mul]

theorem factor_insert (π : Equiv.Perm α) (P : Finset α) (i : α) :
    (if Blocked π P i then factor π P else 0) = 2*(factor π P-factor π (insert i P)) := by
  have he : available π (insert i P) = (available π P).erase (orbit (plain π) i) := by
    rw [show insert i P = P ∪ {i} by ext; simp, available_union,image_singleton,
      Finset.sdiff_singleton_eq_erase]
  rw [factor,factor,he]
  split
  next h =>
    have ha := card_erase_add_one (show orbit (plain π) i ∈ available π P from h)
    rw [← ha,pow_succ]
    ring
  next h => rw [erase_eq_of_notMem h]; ring

theorem blocked_difference (z : ℝ) (w : Equiv.Perm α → ℝ) (P : Finset α) (i : α) :
    softEvent z w P (fun m => Blocked m.2 (P ∪ m.1) i) =
      2*(softTotal z w P - softTotal z w (insert i P)) := by
  rw [softEvent,softTotal,softTotal,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [softWeight,insert_union]
  have he := factor_insert m.2 (P ∪ m.1) i
  by_cases hi : Blocked m.2 (P ∪ m.1) i
  · rw [ite_eq_left hi] at he ⊢
    linear_combination draw z univ m.1 * w m.2 * he
  · rw [ite_eq_right hi] at he ⊢
    linear_combination draw z univ m.1 * w m.2 * he

end Dyson.Core.HalfPlane
