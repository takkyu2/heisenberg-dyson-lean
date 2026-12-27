module
public import Dyson.Core.Dilute.Positive

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {a b z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

def usable (D : Finset (Site L)) (e : Edge L) : Bool := decide (Disjoint D {e.1,tip e})

def active (D : Finset (Site L)) := (sweep L).filter (usable D)

theorem calm_filter (h : D ⊆ B) (l : List (Edge L)) :
    calm p B (l.filter (usable D)) = calm p B l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases he : usable D e = true
    · simp only [List.filter_cons,he,ite_true,calm,List.map_cons,List.prod_cons] at *
      rw [ih]
    · have hh : ¬ Disjoint B {e.1,tip e} :=
        fun g => he (decide_eq_true (Disjoint.mono_left h g))
      rw [List.filter_cons,ite_eq_right he,ih]
      simp [calm,quiet,pick,hh]

theorem isolated (hp : p ∈ Set.Icc (0:ℝ) 1) (hl : ∀ e ∈ l, usable D e = true)
    (B : Finset (Site L)) (r : (Batch.run hp l).Ω) :
    (Batch.run hp l).trial.next (B ∪ D) r = (Batch.run hp l).trial.next B r ∪ D ∧
    (Batch.run hp l).core (B ∪ D) r = (Batch.run hp l).core B r := by
  induction l generalizing B with
  | nil => simp [Batch.run,Batch.blank,sealPins,Trial.next,stop,Exposure.image]
  | cons e l ih =>
    let t := Trial.swap e.1 (tip e) hp
    let v := Batch.run hp l
    change (t.seq v.trial).next _ r = _ ∪ D ∧ _
    change Bool × v.Ω at r
    obtain ⟨u,r⟩ := r
    have he : Disjoint D {e.1,tip e} := of_decide_eq_true (hl e (List.mem_cons_self ..))
    have hf (x) (hx : x ∈ D) : Equiv.swap e.1 (tip e) x = x :=
      Equiv.swap_apply_of_ne_of_ne (fun h => disjoint_left.mp he hx (by rw [h]; simp))
        (fun h => disjoint_left.mp he hx (by rw [h]; simp))
    have ht : t.next (B ∪ D) u = t.next B u ∪ D := by
      have hh : D.image (Equiv.swap e.1 (tip e)) = D := by
        simpa using (Finset.image_congr hf : D.image (Equiv.swap e.1 (tip e)) = D.image id)
      cases u <;> simp [t,Trial.swap,Trial.next,Trial.bit,toss,move,Exposure.image,image_union,hh]
    have hh := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (t.next B u) r
    constructor
    · change Exposure.image (Exposure.follow (t.wire u) (v.trial.wire r)) _ =
        Exposure.image (Exposure.follow (t.wire u) (v.trial.wire r)) _ ∪ D
      rw [image_follow,image_follow]
      change v.trial.next (t.next _ u) r = v.trial.next (t.next B u) r ∪ D
      rw [ht]
      exact hh.1
    · change pick p e.1 (tip e) (B ∪ D) u * v.core (t.next (B ∪ D) u) r =
        pick p e.1 (tip e) B u * v.core (t.next B u) r
      rw [ht]
      exact congrArg₂ (· * ·) (by simp [pick,he]) hh.2

theorem transit (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : 120*p ≤ 1)
    (B : Finset (Site L)) (r : (Batch.run hp (active D)).Ω) :
    let v := Batch.run hp (active D)
    Transition p (Sweeps.debit L p (v.marks r)) (B ∪ D) (v.trial.next B r ∪ D) (v.core B r) := by
  intro v
  obtain ⟨h₁,h₂⟩ := isolated hp (D := D) (l := active D) (fun _ h => (List.mem_filter.mp h).2) B r
  have hw := Batch.run_ok hp (active D)
  dsimp only [v]
  rw [← h₁,← h₂]
  refine transition hp.1 (by linarith) (hw.env.flow _ _) fun hm => ?_
  obtain ⟨h₁,h₂⟩ := hw.still (B ∪ D) r hm
  exact ⟨h₁,h₂.trans (calm_filter subset_union_right _)⟩

theorem degree_filter (l : List (Edge L)) (x : Site L) :
    degree (l.filter (usable D)) x ≤ degree l x := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [List.filter_cons,degree_cons]
    split
    · rw [degree_cons]; exact add_le_add le_rfl ih
    · exact ih.trans (le_add_of_nonneg_left (degree_pos _ _))

theorem cap (D : Finset (Site L)) (hp : 0 ≤ p) (hp' : 120*p ≤ 1) :
    Cap (traffic (active D) p) (Real.exp (120*p)) := by
  have h (l : List (Edge L)) (hl : ∀ x, degree l x ≤ 6) :
      Rows (traffic l p) (Real.exp (120*p)) := by
    intro x
    refine (traffic_row hp hp' l hl x).trans ?_
    nlinarith [hl x,Real.add_one_le_exp (120*p)]
  have g (x) : degree (active D) x ≤ 6 := (degree_filter _ _).trans_eq (degree_six x)
  refine ⟨(traffic_pos _ hp).top,h _ g,?_⟩
  rw [traffic_rev]
  exact h _ fun x => by
    simpa only [degree,List.map_reverse,List.sum_reverse] using g x

theorem debit_limit (D : Finset (Site L)) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let v := Batch.run hp (active D)
    limitAt v.trial (fun r => Sweeps.debit L p (v.marks r)) (8*size L^2*p^2) := by
  intro v
  have h := Batch.run_ok hp (active D)
  have he := (limitAt.const v.trial (4*size L^2*p^2)).add
    (h.rare.scale (mul_nonneg hp.1 (size_pos L)))
  have hl : ((active D).length:ℝ) ≤ size L := by
    rw [← sweep_size]
    exact Nat.cast_le.mpr (List.length_filter_le _ _)
  have := hp.1
  apply he.mono
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 4*p by positivity)) (mul_nonneg hp.1 (size_pos L))
  linarith

end Dyson.Puncture
