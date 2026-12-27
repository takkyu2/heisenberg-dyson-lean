module
public import Dyson.Core.FreeEnergy.Mirror

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Dyson.Core Dyson.Core.Quantum Finset Matrix

namespace Reflect
open scoped Classical
variable {α : Type}

def valid (s : Finset (Mat α)) (l : List (Mat α)) :=
  ∀ x ∈ l, x ∈ s ∧ xᴴ ∈ s
def words (s : Finset (Mat α)) : ℕ → Finset (List (Mat α))
  | 0 => {[]}
  | n+1 => (s.filter fun x => xᴴ ∈ s).biUnion fun x => (words s n).image (x :: ·)

variable {s : Finset (Mat α)} {l r : List (Mat α)} {m k : ℕ}

theorem valid_append : valid s (l++r) ↔ valid s l ∧ valid s r := by
  simp only [valid,List.mem_append]
  grind

theorem valid_rev (h : valid s l) : valid s (rev l) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  rw [conjTranspose_conjTranspose]
  exact (h y hy).symm

theorem words_iff : l ∈ words s k ↔ valid s l ∧ l.length = k := by
  induction k generalizing l with
  | zero => cases l <;> simp [words,valid]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons x l =>
      rw [words,mem_biUnion]
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨w,hw,hh⟩ := mem_image.mp h
        obtain ⟨rfl,rfl⟩ := List.cons.inj hh
        exact ⟨fun a ha => by
          rcases List.mem_cons.mp ha with rfl|ht
          · exact mem_filter.mp hy
          · exact (ih.mp hw).1 _ ht,by simp [(ih.mp hw).2]⟩
      · rintro ⟨hv,hl⟩
        exact ⟨x, mem_filter.mpr (hv _ (by simp)),mem_image.mpr
          ⟨l,ih.mpr ⟨fun a ha => hv _ (List.mem_cons_of_mem _ ha), by simpa using hl⟩,rfl⟩⟩

variable [Fintype α] [DecidableEq α]

structure Maximal (s : Finset (Mat α)) (m : ℕ) (l : List (Mat α)) : Prop where
  allowed : valid s l
  length : l.length = 2*m
  max : ∀ w, valid s w → w.length = 2*m → score m w ≤ score m l

theorem choose_max (h : valid s l) (hl : l.length = 2*m) :
    ∃ v, Maximal s m v ∧ score m l ≤ score m v := by
  have hh : l ∈ words s (2*m) := words_iff.mpr ⟨h,hl⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image _ (score m) ⟨l,hh⟩
  obtain ⟨hu,he⟩ := words_iff.mp hv
  exact ⟨v,⟨hu,he,fun w hw he => hm w (words_iff.mpr ⟨hw,he⟩)⟩,hm _ hh⟩

theorem Maximal.rotate (h : Maximal s m (l++r)) : Maximal s m (r++l) := by
  obtain ⟨hv,hh,hm⟩ := h
  refine ⟨valid_append.mpr (valid_append.mp hv).symm,?_,?_⟩
  · simpa only [List.length_append,add_comm] using hh
  · rw [score_rotate]; exact hm

theorem Maximal.mirror (h : Maximal s m (l++r)) (hl : l.length = m) :
    Maximal s m (l++rev l) := by
  obtain ⟨hv,hh,hm⟩ := h
  obtain ⟨hv,hw⟩ := valid_append.mp hv
  have hr : r.length = m := by simp only [List.length_append] at hh; omega
  refine ⟨valid_append.mpr ⟨hv,valid_rev hv⟩,by simp [hl,two_mul],?_⟩
  intro w h1 h2
  have hu := hm (r++rev r) (valid_append.mpr ⟨hw,valid_rev hw⟩) (by simp [hr,two_mul])
  linarith [hm w h1 h2,score_cs m l r]

theorem Maximal.enlarge (h : Maximal s m (l++r)) (hl : l.length ≤ m) :
    ∃ w, Maximal s m ((rev l ++ l) ++ w) := by
  let u := r.take (m-l.length)
  let v := r.drop (m-l.length)
  have he : u++v=r := List.take_append_drop _ _
  have hu : (l++u).length = m := by
    have hh := h.length
    simp only [List.length_append] at hh
    simp only [u,List.length_append,List.length_take]
    omega
  have ht : Maximal s m ((l++u)++v) := by rw [List.append_assoc,he]; exact h
  have hh : Maximal s m ((l++u++rev u)++rev l) := by
    simpa only [rev_append,List.append_assoc] using ht.mirror hu
  exact ⟨u++rev u,by simpa only [List.append_assoc] using hh.rotate⟩

end Reflect

end Dyson.Core.FreeEnergy
