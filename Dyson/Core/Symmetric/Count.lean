module
public import Dyson.Core.Symmetric.Local

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]

def route (π : Equiv.Perm α) (T : Finset α) (F : Local P) :=
  if (reached π P T).image F.val = T then (1:ℝ) else 0

theorem class_sum (π : Equiv.Perm α) (hn : n ≤ P.card) :
    (∑ T ∈ P.powersetCard n, ∑ F : Local P, route π T F) = (Fintype.card (Local P):ℝ) := by
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hn
  let hit (T : Finset α) (F : Local P) := if U.image F.val = T then (1:ℝ) else 0
  have he (T) (ht : T ∈ P.powersetCard n) : (∑ F : Local P, route π T F) = ∑ F, hit T F := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨G,hG⟩ := move_subset (show reached π P T ⊆ P from inter_subset_left) hU
      (by rw [reached_card π hs,hc,hu])
    rw [← Equiv.sum_comp (Equiv.mulRight G) (route π T)]
    exact sum_congr rfl fun F _ => by
      change (if (reached π P T).image (F.val ∘ G.val) = T then (1:ℝ) else 0) = _
      rw [← image_image,hG]
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  have hf (F : Local P) : U.image F.val ∈ P.powersetCard n := by
    apply mem_powersetCard.mpr
    rw [card_image_of_injective _ F.val.injective,hu]
    exact ⟨fun x hx => by obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact (belongs F j).mpr (hU hj),rfl⟩
  simp [hit,hf]

theorem closed_factor (π : Equiv.Perm α) (F : Local P) :
    HalfPlane.factor (F.val*π) ∅ = (∑ T ∈ P.powerset,route π T F)*HalfPlane.factor π P := by
  rw [← pin_factor _ (Subset.refl (∅ : Finset α)),Finset.sum_mul]
  have he (T) (hT : T ∈ P.powerset) : route π T F * HalfPlane.factor π P =
      ∑ U : Finset α, route π T F * (if Agrees P T (π,U) then (1:ℝ) else 0) := by
    rw [← Finset.mul_sum,pin_factor _ (mem_powerset.mp hT)]
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_eq_single (P ∩ U),route]
  · simp only [fixed_iff]
    split_ifs <;> simp_all
  · intro T ht h
    have hb : ¬Agrees P T (π,U) := by
      intro hh
      apply h; ext i
      by_cases hi : i ∈ P
      · simp [hi,hh.pin hi]
      · have hs : i ∉ T := fun h => hi ((mem_powerset.mp ht) h)
        simp [hi,hs]
    rw [ite_eq_right hb,mul_zero]
  · exact fun h => False.elim (h (mem_powerset.mpr inter_subset_left))

theorem uniform_sum (π : Equiv.Perm α) (P : Finset α) :
    (∑ F : Local P, HalfPlane.factor (F.val*π) ∅) =
      (Fintype.card (Local P):ℝ)*((P.card:ℝ)+1)*HalfPlane.factor π P := by
  simp only [closed_factor,← Finset.sum_mul]
  rw [sum_comm]
  congr 1
  rw [Finset.sum_powerset P]
  rw [sum_congr rfl (fun i h => class_sum π (P := P) (Nat.le_of_lt_succ (mem_range.mp h)))]
  simp [mul_comm]

end Dyson.Core.Symmetric
