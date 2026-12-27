module
public import Dyson.Core.Packing.Comparison
public import Dyson.Core.SpinLaw

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

theorem bound {G A : Mat α} {c : ℝ} (h : State G) (hh : ∀ U i, |value U A i| ≤ c) :
    |avg G A| ≤ c := by
  refine abs_le.mpr ⟨?_,h.mean _ fun U i => (abs_le.mp (hh U i)).2⟩
  have hu := h.mean (-A) (x := c) fun U i => by
    rw [show value U (-A) i = -value U A i by simp [value,change,mul_neg,neg_mul]]
    exact neg_le.mp (abs_le.mp (hh U i)).1
  rw [map_neg] at hu; linarith

theorem swap_bound {G : Op α} (h : State G) (x y : α) : |avg G (pair x y)| ≤ 1 :=
  bound h fun U i => value_unitary U (pair_unitary x y) i

theorem total_bound {G : Op α} (h : State G) : |avg G (Mz α)| ≤ Fintype.card α / (2:ℝ) := by
  apply bound h
  intro U i
  change |value U (rd mag) i| ≤ _
  rw [value_rd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← one_mul (Fintype.card α / (2:ℝ)),← weights_sum U i]
  rw [sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mag_bound σ) (Complex.normSq_nonneg _)

omit [DecidableEq ι] in
theorem remove (e : ι ↪ α) (f : α → ℝ) (g : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |∑ i, f i - ∑ i, g i| ≤ Fintype.card α - (Fintype.card ι:ℝ) + ∑ i, |f (e i) - g i| := by
  let S := univ.map e
  have he : (∑ i, f i) = (∑ i ∈ Sᶜ, f i) + ∑ i, f (e i) := by
    simpa [S,add_comm] using (sum_add_sum_compl S f).symm
  rw [he,add_sub_assoc,← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sum_le_sum_abs _ _))
  apply (abs_sum_le_sum_abs _ _).trans
  have hc : Fintype.card ι ≤ Fintype.card α := Fintype.card_le_of_embedding e
  exact (sum_le_sum (s := Sᶜ) fun i _ => hf i).trans_eq (by simp [S,card_compl,Nat.cast_sub hc])

end Dyson.Core.Packing
