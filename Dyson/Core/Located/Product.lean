module
public import Dyson.Core.Labels.Moving

@[expose] public section
noncomputable section
namespace Dyson.Core.Located
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw Labels Dyson.Core.Geometry Process
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {a : Lift α} {B : Finset α} {l : Filter I} {w : ι → Point}

def allSeen (S B : Finset α) := Ledger.one (S ⊆ B)

theorem erase_iff {i : ι} {S U : Finset ι} : S.erase i ⊆ U ↔ S ⊆ insert i U := by
  constructor
  · intro h j hj;by_cases he : j=i
    · simp [he]
    exact mem_insert_of_mem (h (mem_erase.mpr ⟨he,hj⟩))
  intro h j hj
  exact (mem_insert.mp (h (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1

theorem subset_prob {p : ι → ℝ} {U S : Finset ι} (hs : S ⊆ U) :
    Revelation.flip p U (allSeen S) = ∏ i ∈ S, p i := by
  induction U using Finset.induction_on generalizing S with
  | empty =>
    have he := subset_empty.mp hs
    simp [Revelation.flip,allSeen,Ledger.one,ticket,he]
  | @insert i U hi ih =>
    rw [flip_split _ _ hi]
    by_cases h : i ∈ S
    · have he := erase_iff.mpr hs
      rw [← mul_prod_erase S p h,← ih he,Revelation.flip,Revelation.flip,Finset.mul_sum]
      refine sum_congr rfl fun T hT => ?_
      have hn : ¬S ⊆ T := fun hS => hi (mem_powerset.mp hT (hS h))
      simp only [allSeen,Ledger.one,ite_eq_right hn,← erase_iff]
      ring
    have he : S ⊆ U := fun j hj => (mem_insert.mp (hs hj)).resolve_left (by
      intro e;subst j;exact h hj)
    rw [← ih he,Revelation.flip,Revelation.flip]
    refine sum_congr rfl fun T _ => ?_
    have ht : S ⊆ insert i T ↔ S ⊆ T := by rw [← erase_iff,erase_eq_of_notMem h]
    simp only [allSeen,Ledger.one,ht]
    ring

variable [Fintype α]

theorem required (a : Lift α) (h : ℝ) (S : Finset α) :
    draw h a.perm (allSeen S) =
      ∏ c ∈ S.image (orbit a), showRate h (length a c) := by
  have he : (fun U => allSeen S (sites a U)) = allSeen (S.image (orbit a)) := by
    funext U
    unfold allSeen
    rw [image_subset_iff]
    apply congrArg Ledger.one
    exact propext ⟨fun h i hi => mem_sites.mp (h hi),fun h _ hi => mem_sites.mpr (h _ hi)⟩
  rw [roulette,he,subset_prob (subset_univ _)]

theorem required_le (a : Lift α) (hh : 0 ≤ h) (S : Finset α) {x : α} (hx : x ∈ S)
    (hf : Far r a.perm x) :
    draw h a.perm (allSeen S) ≤ 2 * exp (-h)^r := by
  apply le_trans (b:=draw h a.perm (seen x))
  · apply draw_mono hh
    intro B _
    by_cases he : S ⊆ B
    · simp [allSeen,Ledger.one,he,seen,he hx]
    rw [allSeen,Ledger.one,ite_eq_right he];exact Ledger.one_nn _
  rw [probability,showRate]
  apply (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (Labels.range hh).1
    (Labels.range hh).2 hf.card) (by norm_num)

end Dyson.Core.Located
