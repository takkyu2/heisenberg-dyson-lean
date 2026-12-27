module
public import Dyson.Core.Stable.Colour

/-! Follow a chosen set of inputs until the first cut. On an uncut
cycle either (constant) colour can be used. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
variable {P T U V : Finset α} {i : α}

inductive Trail (σ : Equiv.Perm α) (P T : Finset α) : α → Prop
  | start {i : α} (h : i ∈ T) : Trail σ P T i
  | step {i : α} (h : Trail σ P T i) (hp : σ i ∉ P) : Trail σ P T (σ i)

def trail (σ : Equiv.Perm α) (P T : Finset α) : Finset α := by
  classical
  exact univ.filter (Trail σ P T)

omit [DecidableEq α] in
@[simp] theorem mem_trail : i ∈ trail σ P T ↔ Trail σ P T i := by
  classical
  simp [trail]

def reached (σ : Equiv.Perm α) (P T : Finset α) := P ∩ (trail σ P T).image σ

def Arc (σ : Equiv.Perm α) (P : Finset α) (i j : α) := j ∈ reached σ P {i}

instance (σ : Equiv.Perm α) (P : Finset α) (i j : α) : Decidable (Arc σ P i j) := by
  unfold Arc; infer_instance

omit [Fintype α] in
theorem in_image : i ∈ U.image σ ↔ σ.symm i ∈ U := by
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; simpa
  · intro hi; exact ⟨_,hi,σ.apply_symm_apply _⟩

omit [Fintype α] in
theorem Agrees.pin (h : Agrees P T (σ,U)) (hi : i ∈ P) : i ∈ U ↔ i ∈ T := by
  simpa only [matchAt,ite_eq_left hi] using h i

omit [Fintype α] in
theorem Agrees.free (h : Agrees P T (σ,U)) (hi : i ∉ P) : i ∈ U ↔ σ.symm i ∈ U := by
  simpa only [matchAt,ite_eq_right hi,ends,in_image] using h i

omit [Fintype α] in
theorem agrees_of (hp : ∀ i ∈ P, i ∈ U ↔ i ∈ T)
    (hf : ∀ i ∉ P, i ∈ U ↔ σ.symm i ∈ U) : Agrees P T (σ,U) := by
  intro i
  by_cases hi : i ∈ P
  · simpa only [matchAt,ite_eq_left hi] using hp i hi
  · simpa only [matchAt,ite_eq_right hi,ends,in_image] using hf i hi

theorem agrees_trail (σ : Equiv.Perm α) (h : T ⊆ P) : Agrees P T (σ,trail σ P T) := by
  apply agrees_of
  · intro i hi
    rw [mem_trail]
    refine ⟨?_,fun he => .start he⟩
    rintro (he|⟨_,hn⟩)
    · exact he
    · exact False.elim (hn hi)
  · intro i hi
    rw [mem_trail,mem_trail]
    constructor
    · rintro (he|⟨hx,_⟩)
      · exact False.elim (hi (h he))
      · simpa
    · intro he
      simpa using Trail.step he (by simpa)

theorem Agrees.minimal (h : Agrees P T (σ,U)) (ht : T ⊆ P) : trail σ P T ⊆ U := by
  intro i hi
  rw [mem_trail] at hi
  induction hi with
  | start he => exact (h.pin (ht he)).mpr he
  | @step i ht hp ih => exact (h.free hp).mpr (by simpa)

omit [Fintype α] in
theorem agrees_count (h : Agrees P T (σ,U)) (ht : T ⊆ P) :
    (P ∩ U.image σ).card = T.card := by
  have he : P ∩ U = T := by
    ext i; rw [mem_inter]
    exact ⟨fun hi => (h.pin hi.1).mp hi.2,fun hi => ⟨ht hi,(h.pin (ht hi)).mpr hi⟩⟩
  have hf : U \ P = U.image σ \ P := by
    ext i
    by_cases hi : i ∈ P
    · simp [hi]
    simp only [mem_sdiff,hi,in_image,h.free hi]
  have ha := Finset.card_sdiff_add_card_inter U P
  have hb := Finset.card_sdiff_add_card_inter (U.image σ) P
  rw [hf,inter_comm,he] at ha
  rw [inter_comm,card_image_of_injective _ σ.injective] at hb
  omega

theorem reached_card (σ : Equiv.Perm α) (ht : T ⊆ P) :
    (reached σ P T).card = T.card := agrees_count (agrees_trail σ ht) ht

theorem reached_eq (h : Agrees P T (σ,U)) (ht : T ⊆ P) :
    P ∩ U.image σ = reached σ P T := by
  symm
  apply eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) (image_mono σ (h.minimal ht)))
  rw [agrees_count h ht,agrees_count (agrees_trail σ ht) ht]

theorem reached_iff {j : α} : j ∈ reached σ P T ↔ ∃ i ∈ T, Arc σ P i j := by
  simp only [reached, Arc, mem_inter,in_image,mem_trail]
  constructor
  · rintro ⟨hp,hj⟩
    suffices ∀ k, Trail σ P T k → ∃ i ∈ T, Trail σ P {i} k by
      obtain ⟨i,hi,he⟩ := this _ hj
      exact ⟨i,hi,hp,he⟩
    intro k hk
    induction hk with
    | @start i h => exact ⟨i,h,.start (mem_singleton_self _)⟩
    | step _ h ih =>
      obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,hi,.step he h⟩
  · rintro ⟨i,hi,hp,hj⟩
    refine ⟨hp,?_⟩
    generalize σ.symm j = k at hj ⊢
    induction hj with
    | start h => rw [mem_singleton.mp h]; exact .start hi
    | step _ h ih => exact .step ih h

end Dyson.Core.HalfPlane
