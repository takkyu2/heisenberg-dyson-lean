module
public import Dyson.Core.Stable.Sparse

/-! The first-cut relation is a permutation of the ports. Its mean
overlap is exactly the sum of one-arc probabilities. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {P T : Finset α}
variable {σ : Equiv.Perm α} {i j k : α}

theorem trail_unique (hi : i ∈ P) (hk : k ∈ P) (ha : Trail σ P {i} j) (hb : Trail σ P {k} j) :
    i = k := by
  induction ha with
  | @start j h =>
    have hj := mem_singleton.mp h
    subst j
    exact (mem_singleton.mp ((agrees_trail σ (singleton_subset_iff.mpr hk)).pin hi |>.mp
      (mem_trail.mpr hb)))
  | @step j _ hp ih =>
    have ha := ((agrees_trail σ (singleton_subset_iff.mpr hk)).free hp).mp (mem_trail.mpr hb)
    rw [Equiv.symm_apply_apply] at ha
    exact ih (mem_trail.mp ha)

theorem arc_unique (hi : i ∈ P) (hk : k ∈ P) (ha : Arc σ P i j) (hb : Arc σ P k j) :
    i = k := by
  simp only [Arc,reached,mem_inter,in_image,mem_trail] at ha hb
  exact trail_unique hi hk ha.2 hb.2

theorem arc_exists (σ : Equiv.Perm α) (hi : i ∈ P) : ∃! j, Arc σ P i j := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (reached σ P {i}).card = 1 by
    rw [reached_card _ (singleton_subset_iff.mpr hi),card_singleton])
  simp [Arc,hj]

def dest (σ : Equiv.Perm α) (P : Finset α) (i : P) : P :=
  ⟨(arc_exists σ i.property).choose,(mem_inter.mp (arc_exists σ i.property).choose_spec.1).1⟩

theorem dest_arc (σ : Equiv.Perm α) (P : Finset α) (i : P) :
    Arc σ P i (dest σ P i) := (arc_exists σ i.property).choose_spec.1

def nextPort (σ : Equiv.Perm α) (P : Finset α) : Equiv.Perm P :=
  Equiv.ofBijective (dest σ P) (Finite.injective_iff_bijective.mp fun i j he =>
    Subtype.ext (arc_unique i.property j.property (dest_arc σ P i)
      (by rw [he]; exact dest_arc σ P j)))

theorem next_arc (σ : Equiv.Perm α) (P : Finset α) (i j : P) :
    nextPort σ P i = j ↔ Arc σ P i j := by
  refine ⟨fun h => by rw [← h]; exact dest_arc _ _ _,fun h => ?_⟩
  exact Subtype.ext ((arc_exists σ i.property).unique (dest_arc _ _ i) h)

theorem reached_indicator (h : T ⊆ P) (σ : Equiv.Perm α) (j : α) (c : ℝ) :
    (if j ∈ reached σ P T then c else 0) = ∑ i ∈ T, if Arc σ P i j then c else 0 := by
  by_cases he : j ∈ reached σ P T
  · rw [ite_eq_left he]
    obtain ⟨i,hi,hj⟩ := reached_iff.mp he
    rw [Finset.sum_eq_single_of_mem i hi,ite_eq_left hj]
    exact fun k hk hki => ite_eq_right fun hh => hki (arc_unique (h hk) (h hi) hh hj)
  · rw [ite_eq_right he]
    exact (Finset.sum_eq_zero (fun i hi => ite_eq_right fun hh =>
      he (reached_iff.mpr ⟨i,hi,hh⟩))).symm

theorem fraction_arcs (w : Equiv.Perm α → ℝ) (ht : T ⊆ P) :
    fraction w P T = (∑ i ∈ T, ∑ j ∈ T, prob w P (fun σ => Arc σ P i j)) / T.card := by
  have he (j : α) : prob w P (fun σ => j ∈ reached σ P T) =
      ∑ i ∈ T, prob w P (fun σ => Arc σ P i j) := by
    simp only [prob,event,← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm (s := T)]
    refine sum_congr rfl fun σ _ => ?_
    trans (if j ∈ reached σ P T then w σ * factor σ P else 0)
    · split_ifs <;> rfl
    rw [reached_indicator ht]
    exact sum_congr rfl (fun i _ => by split_ifs <;> rfl)
  rw [fraction]
  simp only [he]
  rw [Finset.sum_comm]

end Dyson.Core.HalfPlane
