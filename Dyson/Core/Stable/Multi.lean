module
public import Dyson.Core.Stable.Pair

/-! Functional representation of multiaffine symbols. Variables that
have been eliminated can remain in the index type. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Complex Function

abbrev Symbol (α : Type) := (α → ℂ) → ℂ

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def Upper (z : α → ℂ) := ∀ i, 0 < (z i).im

def Multi (F : Symbol α) := ∀ z i, ∃ a b : ℂ, ∀ t : ℂ, F (update z i t) = a + b*t

def Free (F : Symbol α) := ∀ z, Upper z → F z ≠ 0

structure Stable (F : Symbol α) : Prop where
  multi : Multi F
  alt : F = 0 ∨ Free F

variable {F G : Symbol α} {z : α → ℂ}

theorem Stable.free (h : Stable F) (he : F ≠ 0) : Free F := h.alt.resolve_left he

theorem Upper.set (h : Upper z) (i : α) {t : ℂ} (ht : 0 < t.im) :
    Upper (update z i t) := by
  intro k
  by_cases he : k = i
  · subst k; rwa [update_self]
  · rw [update_of_ne he]; exact h k

theorem multi_const (a : ℂ) : Multi (fun _ : α → ℂ => a) :=
  fun _ _ => ⟨a,0,fun _ => by ring⟩

theorem multi_var (i : α) : Multi (fun z : α → ℂ => z i) := by
  intro z j
  by_cases he : i = j
  · subst j; exact ⟨0,1,fun t => by simp⟩
  · exact ⟨z i,0,fun t => by simp [he]⟩

theorem stable_zero : Stable (0 : Symbol α) := ⟨multi_const _,Or.inl rfl⟩

theorem Multi.add (h : Multi F) (k : Multi G) : Multi (fun z => F z + G z) := by
  intro z i
  obtain ⟨a,b,ha⟩ := h z i
  obtain ⟨c,d,hc⟩ := k z i
  exact ⟨a+c,b+d,fun t => by dsimp only; rw [ha,hc]; ring⟩

theorem Multi.scale (h : Multi F) (r : ℂ) : Multi (fun z => r*F z) := by
  intro z i
  obtain ⟨a,b,ha⟩ := h z i
  exact ⟨r*a,r*b,fun t => by dsimp only; rw [ha]; ring⟩

theorem Stable.scale (h : Stable F) (r : ℂ) : Stable (fun z => r*F z) := by
  refine ⟨h.multi.scale _,?_⟩
  by_cases hr : r = 0
  · exact Or.inl (funext fun z => by simp [hr])
  rcases h.alt with he|he
  · exact Or.inl (funext fun z => by simp [he])
  exact Or.inr fun z hz => mul_ne_zero hr (he z hz)

theorem Multi.sub (h : Multi F) (k : Multi G) : Multi (fun z => F z - G z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem Multi.set (h : Multi F) (i : α) (t : ℂ) :
    Multi (fun z => F (update z i t)) := by
  intro z j
  by_cases he : j = i
  · subst j
    exact ⟨F (update z i t),0,fun _ => by simp⟩
  obtain ⟨a,b,ha⟩ := h (update z i t) j
  exact ⟨a,b,fun x => by dsimp only; rw [update_comm he,ha]⟩

theorem Stable.set (h : Stable F) (i : α) {t : ℂ} (ht : 0 < t.im) :
    Stable (fun z => F (update z i t)) := by
  refine ⟨h.multi.set _ _,?_⟩
  rcases h.alt with rfl|he
  · exact Or.inl rfl
  exact Or.inr fun z hz => he _ (hz.set _ ht)

theorem Multi.interpolate (h : Multi F) (z : α → ℂ) (i : α) (t : ℂ) :
    F (update z i t) = F (update z i 0) + (F (update z i 1)-F (update z i 0))*t := by
  obtain ⟨a,b,ha⟩ := h z i
  simp only [ha]; ring

def two (z : α → ℂ) (i j : α) (v w : ℂ) := update (update z i v) j w

theorem Multi.pair (h : Multi F) (z : α → ℂ) {i j : α} (hij : i ≠ j) :
    ∃ a b c d, ∀ v w, F (two z i j v w) = form a b c d v w := by
  obtain ⟨a,b,ha⟩ := h (update z j 0) i
  obtain ⟨c,d,hc⟩ := h (update z j 1) i
  refine ⟨a,b,c-a,d-b,?_⟩
  intro v w
  rw [two,h.interpolate _ j w,update_comm hij v 0 z,update_comm hij v 1 z,ha,hc]
  unfold form
  ring

theorem Multi.relabel (h : Multi F) (σ : α ≃ β) : Multi (fun z => F (z ∘ σ)) := by
  intro z i
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨a,b,ha⟩ := h (z ∘ σ) i
  exact ⟨a,b,fun t => by dsimp only; rw [update_comp_eq_of_injective _ σ.injective,ha]⟩

theorem Stable.relabel (h : Stable F) (σ : α ≃ β) : Stable (fun z => F (z ∘ σ)) := by
  refine ⟨h.multi.relabel _,?_⟩
  rcases h.alt with rfl|he
  · exact Or.inl rfl
  exact Or.inr fun z hz => he _ (fun i => hz (σ i))

def shuffle (F : Symbol α) (i j : α) (p : ℝ) : Symbol α :=
  fun z => mix p (F z) (F (z ∘ Equiv.swap i j))

theorem Stable.shuffle (h : Stable F) (i j : α) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Stable (shuffle F i j p) := by
  refine ⟨(h.multi.scale _).add ((h.multi.relabel _).scale _),?_⟩
  rcases h.alt with rfl|hf
  · exact Or.inl (funext fun z => by simp [HalfPlane.shuffle,mix])
  right
  intro z hz
  by_cases hij : i = j
  · subst j
    simpa [HalfPlane.shuffle,mix,sub_mul] using hf z hz
  obtain ⟨a,b,c,d,he⟩ := h.multi.pair z hij
  have hg : Good a b c d := by
    intro v w hv hw
    rw [← he]
    exact hf _ ((hz.set i hv).set j hw)
  have hi : two z i j (z i) (z j) = z := by simp [two]
  have hj : two z i j (z j) (z i) = z ∘ Equiv.swap i j := by
    funext k
    by_cases h1 : k = i
    · subst k; simp [two,hij]
    by_cases h2 : k = j
    · subst k; simp [two]
    simp [two,h1,h2,Equiv.swap_apply_of_ne_of_ne h1 h2]
  convert hg.mix hp _ _ (hz i) (hz j) using 1
  unfold HalfPlane.shuffle
  have h1 := he (z i) (z j)
  rw [hi] at h1
  rw [← hj,h1,he]
  unfold form mix
  ring

end Dyson.Core.HalfPlane
