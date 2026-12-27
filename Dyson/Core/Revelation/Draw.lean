module
public import Dyson.Core.Revelation.Factor

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def ticket (p : ι → ℝ) (U S : Finset ι) := (∏ i ∈ S, p i) * ∏ i ∈ U \ S, (1-p i)
def flip (p : ι → ℝ) (U : Finset ι) (f : Finset ι → ℝ) :=
  ∑ S ∈ U.powerset, ticket p U S * f S

variable {U T S : Finset ι} {p : ι → ℝ}

theorem ticket_pos (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (U S : Finset ι) :
    0 ≤ ticket p U S := mul_nonneg (prod_nonneg fun i _ => (hp i).1)
  (prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)

theorem flip_const (p : ι → ℝ) (U : Finset ι) (x : ℝ) :
    flip p U (fun _ => x) = x := by
  rw [flip,← Finset.sum_mul]
  simp only [ticket,← Finset.prod_add,add_sub_cancel,prod_const_one,one_mul]

theorem flip_split (p : ι → ℝ) (f : Finset ι → ℝ) {i : ι} (hi : i ∉ U) :
    flip p (insert i U) f =
      flip p U (fun S => (1-p i)*f S + p i*f (insert i S)) := by
  rw [flip,sum_powerset_insert hi,flip,← Finset.sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hs : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  rw [ticket,ticket,ticket,show insert i U \ S = insert i (U \ S) from
    by ext k; by_cases he : k = i <;> simp [he,hs],
    show insert i U \ insert i S = U \ S from
    by ext k; by_cases he : k = i <;> simp [he,hi],
    prod_insert (by simp [hi]),prod_insert hs]
  ring

theorem super_sum {R : Type} [AddCommMonoid R] (T : Finset ι) (f : Finset ι → R) :
    (∑ S ∈ univ.filter (T ⊆ ·), f S) = ∑ A ∈ (univ \ T).powerset, f (T ∪ A) := by
  symm
  refine sum_bij (fun A _ => T ∪ A) (fun A _ => mem_filter.mpr ⟨mem_univ _,subset_union_left⟩)
    ?_ ?_ (fun _ _ => rfl)
  · have he (A : Finset ι) (ha : A ∈ (univ \ T).powerset) : (T ∪ A) \ T = A := by
      have hh : Disjoint A T := disjoint_left.mpr fun _ hi => (mem_sdiff.mp
        (mem_powerset.mp ha hi)).2
      apply Finset.ext; intro k
      exact ⟨fun h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2,
        fun h => mem_sdiff.mpr ⟨mem_union.mpr (Or.inr h),disjoint_left.mp hh h⟩⟩
    intro A ha B hb h
    rw [← he A ha,← he B hb,h]
  intro S hs
  exact ⟨S \ T,mem_powerset.mpr (sdiff_subset_sdiff (subset_univ S) Subset.rfl),
    union_sdiff_of_subset (mem_filter.mp hs).2⟩

theorem decompose {R : Type} [AddCommMonoid R] (f : Finset ι → Finset ι → R) :
    (∑ S, ∑ T ∈ S.powerset, f S T) =
      ∑ T, ∑ A ∈ (univ \ T).powerset, f (T ∪ A) T := by
  have he (S : Finset ι) : S.powerset = univ.filter (· ⊆ S) := by ext; simp
  conv_lhs => simp only [he,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun T _ => by rw [← sum_filter,super_sum]

end Dyson.Core.Revelation
