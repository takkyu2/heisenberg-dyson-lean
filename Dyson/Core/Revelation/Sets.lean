module
public import Dyson.Core.Arc.Budget
public import Dyson.Core.Diamagnetic.Fourth

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def Closed (a : Lift α) (B : Finset α) := B.image a.perm = B

instance (a : Lift α) (B : Finset α) : Decidable (Closed a B) := by unfold Closed; infer_instance

theorem candidate (a : Lift α) (B : Finset α) : Candidate (move a.perm) ∅ B ↔ Closed a B := by
  simp [Candidate,Exposure.image,move,clear,Closed]

def domain (a : Lift α) := univ.filter (Closed a)
def sites (a : Lift α) (S : Finset (Cycle a)) := univ.filter (fun i => orbit a i ∈ S)

@[simp] theorem mem_sites {S : Finset (Cycle a)} : i ∈ sites a S ↔ orbit a i ∈ S := by
  simp [sites]

theorem collect_cycles (a : Lift α) (S : Finset (Cycle a)) :
    (sites a S).image (orbit a) = S := by
  ext c
  obtain ⟨i,rfl⟩ := orbit_surjective a c
  simp only [mem_image,mem_sites]
  exact ⟨fun ⟨j,hj,he⟩ => he ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem sites_closed (a : Lift α) (S : Finset (Cycle a)) : Closed a (sites a S) := by
  ext i; rw [in_image]; simp

theorem Closed.recover (h : Closed a B) : sites a (B.image (orbit a)) = B := by
  ext i
  rw [mem_sites,mem_image]
  refine ⟨fun ⟨j,hj,he⟩ => ?_,fun hi => ⟨i,hi,rfl⟩⟩
  have hc := (candidate a B).mpr h
  exact orbit_stays hc.stays hj (orbit_eq.mp he)

theorem sites_subset {S T : Finset (Cycle a)} : sites a S ⊆ sites a T ↔ S ⊆ T := by
  constructor
  · intro hh
    simpa only [collect_cycles] using image_mono (f := orbit a) hh
  intro hh i hi; exact mem_sites.mpr (hh (mem_sites.mp hi))

theorem sites_sum {R : Type} [AddCommMonoid R] (a : Lift α) (S : Finset (Cycle a))
    (f : α → R) : ∑ i ∈ sites a S, f i = ∑ c ∈ S, ∑ i : fiber a c, f (point i) := by
  rw [sites,sum_filter,← cycle_sum a]
  conv_rhs => rw [← show univ.filter (fun c => c ∈ S) = S from by simp,sum_filter]
  refine sum_congr rfl fun c _ => ?_
  have he (i : fiber a c) : orbit a (point i) = c := i.property
  by_cases hc : c ∈ S <;> simp [he,hc]

theorem sites_size (a : Lift α) (S : Finset (Cycle a)) :
    (sites a S).card = ∑ c ∈ S, length a c := by
  simpa [length] using sites_sum a S (fun _ => (1:ℕ))

def shift (a : Lift α) (B : Finset α) := ∑ i ∈ B, d a i

theorem sites_shift (a : Lift α) (S : Finset (Cycle a)) :
    shift a (sites a S) = ∑ c ∈ S, (displacement a c:ℝ) := by
  simp [shift,sites_sum,d,displacement]

theorem sum_closed {R : Type} [AddCommMonoid R] (a : Lift α) (f : Finset α → R) :
    (∑ B ∈ domain a, f B) = ∑ S, f (sites a S) := by
  symm
  refine sum_bij (fun S _ => sites a S) (fun S _ => mem_filter.mpr
    ⟨mem_univ _,sites_closed _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · intro S _ T _ he
    rw [← collect_cycles a S,← collect_cycles a T,he]
  intro B hB
  exact ⟨_,mem_univ _,Closed.recover (mem_filter.mp hB).2⟩

def inside (a : Lift α) (B : Finset α) := (domain a).filter (· ⊆ B)

theorem inside_sum {R : Type} [AddCommMonoid R] (a : Lift α) (S : Finset (Cycle a))
    (f : Finset α → R) :
    (∑ D ∈ inside a (sites a S), f D) = ∑ T ∈ S.powerset, f (sites a T) := by
  rw [inside,sum_filter,sum_closed]
  simp only [sites_subset,← sum_filter]
  congr 1; ext; simp

theorem frozen_card (a : Lift α) (B : Finset α) :
    (inside a B).card = Frozen (move a.perm) B := by
  unfold inside domain Frozen
  rw [filter_filter]
  simp only [Closed,Exposure.image,move,and_comm]
  rfl

theorem shift_seen {t : Trial α Ω} (a : Experiment t) (r : Ω) (h : D ⊆ B) :
    shift (a.path (t.view B r)) D = shift (a.path r) D := by
  exact sum_congr rfl fun i hi => congrArg Int.cast (a.exposed B r i (h hi))

theorem domain_seen {t : Trial α Ω} (a : Experiment t) (r : Ω) (B : Finset α) :
    inside (a.path (t.view B r)) B = inside (a.path r) B := by
  ext D; simp only [inside,domain,mem_filter,mem_univ,true_and]
  have he (h : D ⊆ B) : Closed (a.path (t.view B r)) D ↔ Closed (a.path r) D := by
    unfold Closed; rw [image_congr (s := D) (fun i hi => a.at_seen B r (h hi))]
  exact and_congr_left he

end Dyson.Core.Revelation
