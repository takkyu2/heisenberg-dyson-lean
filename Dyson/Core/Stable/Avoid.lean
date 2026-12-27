module
public import Dyson.Core.Stable.Trails

/-! Counting the remaining colours by the actual cycles that avoid
the cuts. The same factor occurs for every boundary input. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
variable {P T U V : Finset α}

def plain (σ : Equiv.Perm α) : Lift α := ⟨σ,0⟩

def available (σ : Equiv.Perm α) (P : Finset α) : Finset (Cycle (plain σ)) :=
  univ \ P.image (orbit (plain σ))

def factor (σ : Equiv.Perm α) (P : Finset α) : ℝ :=
  2 ^ (available σ P).card

def Blocked (σ : Equiv.Perm α) (P : Finset α) (i : α) :=
  orbit (plain σ) i ∈ available σ P

instance (σ : Equiv.Perm α) (P : Finset α) (i : α) : Decidable (Blocked σ P i) := by
  unfold Blocked; infer_instance

omit [DecidableEq α] in
theorem blocked_iff {i : α} : Blocked σ P i ↔ ∀ j ∈ P, ¬ σ.SameCycle j i := by
  rw [Blocked,available,mem_sdiff,mem_image]
  simp only [mem_univ,true_and,orbit_eq,not_exists,not_and]
  rfl

omit [Fintype α] in
theorem avoids_iff : Agrees P ∅ (σ,U) ↔
    (∀ i ∈ P, i ∉ U) ∧ ∀ i, i ∈ U ↔ σ.symm i ∈ U := by
  constructor
  · intro h
    have he : P ∩ U.image σ = ∅ := card_eq_zero.mp (agrees_count h (empty_subset P))
    have hd (i) (hi : i ∈ P) : i ∉ U := by simpa using h.pin hi
    refine ⟨hd,?_⟩
    intro i
    by_cases hi : i ∈ P
    · have hf : σ.symm i ∉ U := fun hb => notMem_empty i (he ▸ mem_inter.mpr ⟨hi,in_image.mpr hb⟩)
      simp [hd i hi,hf]
    · exact h.free hi
  · rintro ⟨hd,he⟩
    exact agrees_of (fun i hi => by simp [hd i hi]) (fun i _ => he i)

theorem avoids_orbit (h : Agrees P ∅ (σ,U)) {i j : α}
    (hc : orbit (plain σ) i = orbit (plain σ) j) : i ∈ U ↔ j ∈ U := by
  obtain ⟨n,hj⟩ := (orbit_eq.mp hc).exists_nat_pow_eq
  change (σ^n) i = j at hj
  subst j
  clear hc
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,(avoids_iff.mp h).2 (σ _),Equiv.symm_apply_apply]
    exact ih

def collect {σ : Equiv.Perm α} (S : Finset (Cycle (plain σ))) : Finset α :=
  univ.filter (fun i => orbit (plain σ) i ∈ S)

theorem collect_avoids {S : Finset (Cycle (plain σ))} (h : S ⊆ available σ P) :
    Agrees P ∅ (σ,collect S) := by
  rw [avoids_iff]
  constructor
  · intro i hi hu
    have he := h (mem_filter.mp hu).2
    exact (mem_sdiff.mp he).2 (mem_image_of_mem _ hi)
  · intro i
    have he : orbit (plain σ) (σ.symm i) = orbit (plain σ) i := orbit_inv _ i
    simp [collect,he]

theorem collect_image (h : Agrees P ∅ (σ,U)) :
    collect (U.image (orbit (plain σ))) = U := by
  ext i
  simp only [collect,mem_filter,mem_univ,true_and,mem_image]
  exact ⟨fun ⟨j,hj,he⟩ => (avoids_orbit h he).mp hj,fun hi => ⟨i,hi,rfl⟩⟩

omit [DecidableEq α] in
theorem image_collect (S : Finset (Cycle (plain σ))) :
    (collect S).image (orbit (plain σ)) = S := by
  ext c
  obtain ⟨i,rfl⟩ := orbit_surjective _ c
  simp only [collect,mem_image,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨j,hj,he⟩ => he ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem image_available (h : Agrees P ∅ (σ,U)) : U.image (orbit (plain σ)) ⊆ available σ P := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro he
  obtain ⟨j,hj,hc⟩ := mem_image.mp he
  exact (avoids_iff.mp h).1 _ hj ((avoids_orbit h hc).mpr hi)

theorem avoids_card (σ : Equiv.Perm α) (P : Finset α) :
    (univ.filter fun U => Agrees P ∅ (σ,U)).card = 2 ^ (available σ P).card := by
  rw [← Finset.card_powerset]
  refine card_bij (fun U _ => U.image (orbit (plain σ))) ?_ ?_ ?_
  · exact fun _ h => mem_powerset.mpr (image_available (mem_filter.mp h).2)
  · intro U hu V hv he
    rw [← collect_image (mem_filter.mp hu).2,← collect_image (mem_filter.mp hv).2,he]
  · intro S hs
    exact ⟨collect S,mem_filter.mpr ⟨mem_univ _,collect_avoids (mem_powerset.mp hs)⟩,image_collect _⟩

def diff (V U : Finset α) := (U \ V) ∪ (V \ U)

omit [Fintype α] in
theorem diff_involution (V : Finset α) : Function.Involutive (diff V) := by
  intro U
  ext i
  simp only [diff,mem_union,mem_sdiff]
  tauto

theorem shift_agrees (h : T ⊆ P) :
    Agrees P T (σ,U) ↔ Agrees P ∅ (σ,diff (trail σ P T) U) := by
  have hv := agrees_trail σ h
  unfold Agrees
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ P
  · simp only [matchAt,ite_eq_left hi,diff,mem_union,mem_sdiff,hv.pin hi,notMem_empty]
    tauto
  · simp only [matchAt,ite_eq_right hi,ends,in_image,diff,mem_union,mem_sdiff]
    rw [hv.free hi]
    tauto

theorem colour_count (σ : Equiv.Perm α) (h : T ⊆ P) :
    (univ.filter fun U => Agrees P T (σ,U)).card = 2 ^ (available σ P).card := by
  rw [← avoids_card]
  refine card_bij (fun U _ => diff (trail σ P T) U) ?_ ?_ ?_
  · exact fun U hu => mem_filter.mpr ⟨mem_univ _,(shift_agrees h).mp (mem_filter.mp hu).2⟩
  · exact fun _ _ _ _ he => (diff_involution _).injective he
  · intro U hu
    refine ⟨diff (trail σ P T) U,mem_filter.mpr ⟨mem_univ _,(shift_agrees h).mpr ?_⟩,
      diff_involution _ U⟩
    rw [diff_involution _ U]
    exact (mem_filter.mp hu).2

end Dyson.Core.HalfPlane
