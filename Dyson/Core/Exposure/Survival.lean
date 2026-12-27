module
public import Dyson.Core.Exposure.Reveal

/-! Relate the coloured output event to the first-hit event, with
soft pins taking priority over terminal tests. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Exposure
open Finset Matrix Network HalfPlane
open scoped Classical

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
variable {a : Board (D ⊕ I)} {B : Finset (D ⊕ I)} {x : D ⊕ I} {j : I}

omit [Fintype D] in
theorem not_back (hc : Candidate a (ports D I) B) (hx : x ∉ B) : a.2 x ∉ B := by
  intro he
  have hi : a.2 x ∈ image a B := by rw [hc.2.1]; exact he
  rw [end_image,Equiv.symm_apply_apply] at hi
  exact hx hi

omit [Fintype D] in
theorem trail_bound (hc : Candidate a (ports D I) B)
    (ht : Trail a.2 (ports D I ∪ a.1) (ports D I) x) :
    x ∉ B ∧ ∀ j, Hit (arrow (discard a B)) x j →
      ∃ i : I, Hit (arrow (discard a B)) (Sum.inr i) j := by
  induction ht with
  | @start i hi =>
    refine ⟨fun hb => disjoint_left.mp hc.1 hb hi,?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact fun _ h => ⟨i,h⟩
  | @step x _ hp ih =>
    have hd := not_back hc ih.1
    refine ⟨hd,?_⟩
    have he : arrow (discard a B) x (a.2 x) = 1 := by
      rw [arrow_one]
      refine ⟨?_,rfl⟩
      change a.2 x ∉ a.1 ∪ B
      rw [mem_union]
      exact not_or.mpr ⟨fun ha => hp (mem_union_right _ ha),hd⟩
    cases hv : a.2 x with
    | inr i => exact fun j h => ⟨i,h⟩
    | inl d =>
      rw [hv] at he
      exact fun j h => ih.2 j (.via he h)

theorem survivor_hit (hc : Candidate a (ports D I) B)
    (h : Sum.inr j ∈ survivors (ports D I) (ports D I) a) :
    ∃ i : I, Hit (arrow (discard a B)) (Sum.inr i) j := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp h
  obtain ⟨x,hx,he⟩ := mem_image.mp (mem_inter.mp hj).2
  have ha := trail_bound hc (mem_trail.mp hx)
  apply ha.2 j
  apply Hit.endAt
  rw [arrow_one]
  refine ⟨?_,he⟩
  change a.2 x ∉ a.1 ∪ B
  rw [he,mem_union]
  exact not_or.mpr ⟨hn,fun hb => disjoint_left.mp hc.1 hb (port_mem _)⟩

theorem hit_survivor
    (h : Hit (arrow (discard a B)) x j)
    (ht : Trail a.2 (ports D I ∪ a.1) (ports D I) x) :
    Sum.inr j ∈ survivors (ports D I) (ports D I) a := by
  induction h with
  | @endAt x j h =>
    rw [arrow_one] at h
    change a.2 x ∉ a.1 ∪ B ∧ a.2 x = _ at h
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_left _ (port_mem _),
      mem_image.mpr ⟨x,mem_trail.mpr ht,h.2⟩⟩,?_⟩
    exact fun hs => h.1 (mem_union_left _ (h.2.symm ▸ hs))
  | @via x d j h _ ih =>
    rw [arrow_one] at h
    change a.2 x ∉ a.1 ∪ B ∧ a.2 x = _ at h
    apply ih
    rw [← h.2]
    apply Trail.step ht
    rw [mem_union]
    exact not_or.mpr ⟨by rw [h.2]; exact inner_mem _,fun hs => h.1 (mem_union_left _ hs)⟩

theorem survivor_indicator (hc : Candidate a (ports D I) B) (j : I) :
    (if Sum.inr j ∈ survivors (ports D I) (ports D I) a then (1:ℝ) else 0) =
      ∑ i : I, first (arrow (discard a B)) i j := by
  have hj (i : I) (h : Hit (arrow (discard a B)) (Sum.inr i) j) :
      Arc a.2 (ports D I ∪ a.1) (Sum.inr i) (Sum.inr j) := by
    have he : ∀ x, Hit (arrow (discard a B)) x j →
        Trail a.2 (ports D I ∪ a.1) {Sum.inr i} x →
          Arc a.2 (ports D I ∪ a.1) (Sum.inr i) (Sum.inr j) := by
      clear h
      intro x hx ht
      induction hx with
      | @endAt x j h =>
        rw [arrow_one] at h
        exact mem_inter.mpr ⟨mem_union_left _ (port_mem _),mem_image.mpr ⟨x,mem_trail.mpr ht,h.2⟩⟩
      | @via x d j h _ ih =>
        rw [arrow_one] at h
        change a.2 x ∉ a.1 ∪ B ∧ a.2 x = _ at h
        apply ih
        rw [← h.2]
        apply Trail.step ht
        rw [mem_union]
        exact not_or.mpr ⟨by rw [h.2]; exact inner_mem _,fun hs => h.1 (mem_union_left _ hs)⟩
    exact he _ h (.start (mem_singleton_self _))
  split
  next hs =>
    obtain ⟨i,hi⟩ := survivor_hit hc hs
    rw [Fintype.sum_eq_single i]
    · simp [first,hitValue,hi]
    · intro k hk
      have he : ¬Hit (arrow (discard a B)) (Sum.inr k) j := fun h =>
        hk (Sum.inr.inj (arc_unique (mem_union_left _ (port_mem _)) (mem_union_left _ (port_mem _))
          (hj k h) (hj i hi)))
      simp [first,hitValue,he]
  next hs =>
    symm
    exact sum_eq_zero fun i _ => by
      have he : ¬Hit (arrow (discard a B)) (Sum.inr i) j :=
        fun hi => hs (hit_survivor hi (.start (port_mem i)))
      simp [first,hitValue,he]

end Dyson.Core.Exposure
