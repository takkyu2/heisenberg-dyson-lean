module
public import Dyson.Core.Stable.Arc

/-! Integrate independent pins before applying negative dependence.
Here z is the survival probability. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Function Finset Complex

variable {α : Type} [DecidableEq α] {U S : Finset α} {i : α} {z : ℝ}

def draw (z : ℝ) (U S : Finset α) : ℝ := ∏ i ∈ U, if i ∈ S then 1-z else z

theorem draw_nonneg (h : z ∈ Set.Icc (0:ℝ) 1) (U S : Finset α) : 0 ≤ draw z U S := by
  exact prod_nonneg fun _ _ => by split; exact sub_nonneg.mpr h.2; exact h.1

theorem draw_skip (z : ℝ) (hi : i ∉ U) (hs : S ⊆ U) :
    draw z (insert i U) S = z * draw z U S := by
  simp [draw,prod_insert hi,show i ∉ S from fun he => hi (hs he)]

theorem draw_take (z : ℝ) (hi : i ∉ U) (S : Finset α) :
    draw z (insert i U) (insert i S) = (1-z)*draw z U S := by
  rw [draw,prod_insert hi,ite_eq_left (mem_insert_self _ _)]
  congr 1
  exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]

theorem draw_total (z : ℝ) (U : Finset α) : ∑ S ∈ U.powerset, draw z U S = 1 := by
  induction U using Finset.induction_on with
  | empty => rw [powerset_empty,sum_singleton]; simp [draw]
  | @insert i U hi ih =>
    rw [sum_powerset_insert hi]
    have he : ∑ S ∈ U.powerset, draw z (insert i U) S =
        ∑ S ∈ U.powerset, z * draw z U S :=
      sum_congr rfl fun _ hs => draw_skip _ hi (mem_powerset.mp hs)
    simp only [he,draw_take z hi,← Finset.mul_sum,ih]
    ring

theorem draw_avoid (z : ℝ) (U A : Finset α) :
    (∑ S ∈ U.powerset, if Disjoint S A then draw z U S else 0) = z^(U ∩ A).card := by
  induction U using Finset.induction_on with
  | empty => rw [powerset_empty,sum_singleton]; simp [draw]
  | @insert i U hi ih =>
    rw [sum_powerset_insert hi]
    have he : (∑ S ∈ U.powerset, if Disjoint S A then draw z (insert i U) S else 0) =
        z * z^(U ∩ A).card := by
      rw [← ih,Finset.mul_sum]
      exact sum_congr rfl fun _ hs => by rw [draw_skip z hi (mem_powerset.mp hs),mul_ite,mul_zero]
    rw [he]
    by_cases ha : i ∈ A
    · have ht : insert i U ∩ A = insert i (U ∩ A) := by ext; simp; grind
      simp [ht,disjoint_insert_left,ha,card_insert_of_notMem (show i ∉ U ∩ A by simp [hi]),
        pow_succ,mul_comm]
    · have ht : insert i U ∩ A = U ∩ A := by ext; simp; grind
      simp only [ht,disjoint_insert_left,ha,not_false_eq_true,true_and,draw_take z hi]
      have hf : (∑ S ∈ U.powerset, if Disjoint S A then (1-z)*draw z U S else 0) =
          (1-z)*z^(U ∩ A).card := by
        rw [← ih,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by rw [mul_ite,mul_zero]
      rw [hf]; ring

variable [Fintype α] {F : Symbol α}

theorem Stable.average (h : Stable F) (i : α) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Stable (fun x => (z:ℂ)*F x + (1-(z:ℂ))*F (update x i 1)) := by
  have hm := (h.multi.scale (z:ℂ)).add ((h.multi.set i 1).scale (1-(z:ℂ)))
  rcases hz.1.eq_or_lt with he|he
  · subst z; simpa using h.real i 1
  refine ⟨hm,?_⟩
  rcases h.alt with rfl|hf
  · exact Or.inl (funext fun _ => by simp)
  right
  intro x hx
  let y := (z:ℂ)*x i + (1-(z:ℂ))
  have hy : 0 < y.im := by simpa [y] using mul_pos he (hx i)
  have ht := hf _ (hx.set i hy)
  have h1 := h.multi.interpolate x i (x i)
  rw [update_eq_self] at h1
  rw [h.multi.interpolate] at ht
  have heq : (z:ℂ)*F x + (1-(z:ℂ))*F (update x i 1) =
      F (update x i 0) + (F (update x i 1)-F (update x i 0))*y := by
    unfold y
    linear_combination (z:ℂ) * h1
  exact heq.trans_ne ht

end Dyson.Core.HalfPlane
