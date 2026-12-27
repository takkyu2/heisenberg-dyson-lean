module
public import Dyson.Core.Revelation.Sets

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Function
def Aff (F : (α → ℝ) → ℝ) :=
  ∀ f i, F f = (1-f i)*F (update f i 0) + f i*F (update f i 1)

theorem Aff.eq {F G : (α → ℝ) → ℝ} (hf : Aff F) (hg : Aff G)
    (h : ∀ f, (∀ i, f i = 0 ∨ f i = 1) → F f = G f) (f : α → ℝ) : F f = G f := by
  suffices ∀ S : Finset α, ∀ g, (∀ i ∉ S, g i = 0 ∨ g i = 1) → F g = G g from
    this univ f (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun g he => h g (fun i => he i (notMem_empty i))
  | @insert i S _ ih =>
    intro g he
    rw [hf g i,hg g i,ih (update g i 0),ih (update g i 1)] <;>
      intro j _ <;> by_cases hj : j = i <;>
      first | subst j; simp | rw [update_of_ne hj]; exact he j (by simp_all)

def signed (a : Lift α) (f : α → ℝ) := (1 - route a.perm * diagonal f).det
def packet (a : Lift α) (f : α → ℝ) (c : Cycle a) := ∏ i ∈ sites a {c}, f i
def cycles (a : Lift α) (f : α → ℝ) := ∏ c, (1 - packet a f c)

theorem signed_aff (a : Lift α) : Aff (signed a) := by
  intro f i
  have hl : Linked (diagonal (update f i 0)) (diagonal (update f i 1)) := by
    refine ⟨fun j => if j = i then 1 else 0,fun j => if j = i then 1 else 0,?_⟩
    ext j k; by_cases hj : j=i <;> by_cases hk : k=i <;>
      by_cases he : j=k <;> simp_all [vecMulVec_apply]
  have he : blend (f i) (diagonal (update f i 0)) (diagonal (update f i 1)) = diagonal f := by
    ext j k
    by_cases hj : j=i <;> by_cases hk : k=i <;> by_cases h : j=k <;>
      simp_all [blend]; ring
  have hh := det_gate hl (f i) 1 (-route a.perm) 1
  rw [he] at hh
  simpa only [signed,Matrix.neg_mul,mul_one,sub_eq_add_neg] using hh

theorem cycles_aff (a : Lift α) : Aff (cycles a) := by
  intro f i
  let c := orbit a i
  have he (t : ℝ) : ∏ j ∈ univ.erase c, (1-packet a (update f i t) j) =
      ∏ j ∈ univ.erase c, (1-packet a f j) := by
    refine prod_congr rfl fun j hj => congrArg (fun v : ℝ => 1-v) (prod_congr rfl ?_)
    intro k hk
    exact update_of_ne (show k ≠ i by
      intro h; subst k; exact (mem_erase.mp hj).1 (mem_singleton.mp (mem_sites.mp hk)).symm) _ _
  have hi : i ∈ sites a {c} := mem_sites.mpr (mem_singleton_self _)
  have hu (t : ℝ) : packet a (update f i t) c = t*(∏ j ∈ (sites a {c}).erase i, f j) := by
    rw [packet,← mul_prod_erase _ _ hi,update_self]
    congr 1
    exact prod_congr rfl fun j hj => update_of_ne (mem_erase.mp hj).1 _ _
  have hr : packet a f c = f i * ∏ j ∈ (sites a {c}).erase i, f j :=
    (mul_prod_erase _ _ hi).symm
  simp only [cycles,← mul_prod_erase _ _ (mem_univ c),he,hu,hr]
  ring

theorem signed_eq (a : Lift α) (f : α → ℝ) : signed a f = cycles a f := by
  refine (signed_aff a).eq (cycles_aff a) ?_ f
  intro g hg
  let P := univ.filter (fun i => g i = 0)
  have hd : diagonal g = blind P := by
    rw [blind_eq]; congr 1
    funext i; rcases hg i with h|h <;> simp [P,h]
  let b := discard (move a.perm) P
  have he (i : α) : i ∈ covered b ↔ ∀ j, orbit a j = orbit a i → g j = 1 := by
    simp only [covered,captured,mem_filter,mem_univ,true_and,blocked_iff,b,Exposure.discard,move,
      empty_union,P,orbit_eq]
    constructor
    · intro h j hj
      exact (hg j).resolve_left fun h₁ => h _ h₁ hj
    rintro h j hj hh
    exact zero_ne_one (hj.symm.trans (h _ hh))
  rw [signed,hd,← arrow_move]
  change (1-arrow (move a.perm)*arrow (stop P)).det = _
  rw [← discard_arrow,det_indicator (arrow_routing _),cycles]
  split
  · next h =>
    have hc : covered b = ∅ := (no_loops _).mp h
    symm; apply prod_eq_one
    intro c _
    obtain ⟨i,rfl⟩ := orbit_surjective a c
    have hn : i ∉ covered b := by rw [hc]; simp
    rw [he] at hn
    push Not at hn
    obtain ⟨j,hj,hn⟩ := hn
    rw [packet,prod_eq_zero (mem_sites.mpr (mem_singleton.mpr hj)) ((hg j).resolve_right hn),sub_zero]
  · next h =>
    have hc : covered b ≠ ∅ := mt (no_loops _).mpr h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hc
    symm; apply prod_eq_zero (mem_univ (orbit a i))
    exact sub_eq_zero.mpr (prod_eq_one (fun j hj =>
      (he i).mp hi _ (mem_singleton.mp (mem_sites.mp hj)))).symm

end Dyson.Core.Revelation
