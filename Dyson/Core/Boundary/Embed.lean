module
public import Dyson.Core.Boundary.Parallel
public import Dyson.Core.Boundary.Cost

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ ι κ ξ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ξ] [DecidableEq ξ] {n m k : ℕ} {s h p : ℝ}

abbrev Outer (f : α ↪ γ) := {x // x ∉ Set.range f}

def enlarge (f : α ↪ γ) : α ⊕ Outer f ≃ γ :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun x => x ∈ Set.range f))

theorem embedded [NeZero k] (a : α ↪ γ) (b : ι ↪ ξ) {σ : ι → Equiv.Perm α}
    {υ : ξ → Equiv.Perm γ}
    (hi : ∀ i x, υ (b i) (a x) = a (σ i x))
    (hj : ∀ i x, x ∉ Set.range a → υ (b i) x = x)
    (ho : ∀ i, i ∉ Set.range b → ∀ x, υ i (a x) = a x)
    (hs : 0 ≤ s) (h : ℝ) (F : Signals k ι → ℝ) :
    expectation υ s h (fun z => F (pull b z)) = expectation σ s h F := by
  have hh (i : Outer b) (x : γ) : υ i.val x ∉ Set.range a ↔ x ∉ Set.range a := by
    apply not_congr
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,(υ i.val).injective ((ho _ i.property y).trans hy)⟩
    · rintro ⟨y,rfl⟩;exact ⟨y,(ho _ i.property y).symm⟩
  let τ := fun i : Outer b => (υ i.val).subtypePerm (p:=fun x => x ∉ Set.range a) (hh i)
  have hsplit : Split (enlarge a) (enlarge b) σ τ υ := by
    constructor
    · intro i
      ext x : 1
      obtain ⟨y|y,rfl⟩ := (enlarge a).surjective x
      · rw [join_left];exact hi i y
      rw [join_right];exact hj i _ y.property
    intro i
    ext x : 1
    obtain ⟨y|y,rfl⟩ := (enlarge a).surjective x
    · rw [join_left];exact ho i.val i.property y
    rw [join_right];rfl
  exact hsplit.isolate hs h F

variable {P : ℕ} [NeZero P] {L : ℕ} [NeZero L]

theorem swap_embed (a : α ↪ γ) (x y z : α) :
    Equiv.swap (a x) (a y) (a z) = a (Equiv.swap x y z) := by
  by_cases h : z=x <;> by_cases k : z=y <;> simp [Equiv.swap_apply_def,h,k]

def located (a : Site L ↪ Site P) : Edge L ↪ Edge P :=
  a.prodMap (Embedding.refl _)

structure Slice (a : Site L ↪ Site P) (D : Finset (Edge L)) (U : Finset (Edge P)) : Prop where
  matchD : ∀ e, located a e ∈ U ↔ e ∈ D
  matchTip : ∀ e, e ∉ D → tip (located a e) = a (tip e)
  outer : ∀ e : Edge P, e ∉ U → tip e ∈ Set.range a → e.1 ∈ Set.range a

theorem located_range (a : Site L ↪ Site P) (e : Edge P) :
    e ∈ Set.range (located a) ↔ e.1 ∈ Set.range a := by
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨i.1,rfl⟩
  rintro ⟨x,hx⟩;exact ⟨(x,e.2),Prod.ext hx rfl⟩

theorem Slice.isolate [NeZero k] {a : Site L ↪ Site P} {D : Finset (Edge L)}
    {U : Finset (Edge P)} (H : Slice a D U) (hs : 0 ≤ s) (h : ℝ) (F : Scenario L k → ℝ) :
    sever U s h (fun z => F (pull (located a) z)) = sever D s h F := by
  have he : ∀ z : Scenario P k, pull (located a) (purge U z) = purge D (pull (located a) z) := by
    intro z;ext c
    rw [pull_mem,purge,purge,mem_filter,mem_filter,pull_mem,H.matchD]
  unfold sever
  simp only [Function.comp_def,he]
  refine embedded a (located a) ?_ ?_ ?_ hs h (F ∘ purge D)
  · intro i x
    by_cases h : i ∈ D
    · simp [mute,H.matchD,h]
    simp only [mute,H.matchD,h,ite_false,edgeSwap,H.matchTip i h]
    exact swap_embed a i.1 (tip i) x
  · intro i x hx
    by_cases h : i ∈ D
    · simp [mute,H.matchD,h]
    simp only [mute,H.matchD,h,ite_false,edgeSwap,H.matchTip i h]
    exact Equiv.swap_apply_of_ne_of_ne (fun he => hx ⟨i.1,he.symm⟩)
      (fun he => hx ⟨tip i,he.symm⟩)
  intro i hi x
  rw [located_range] at hi
  by_cases h : i ∈ U
  · simp [mute,h]
  rw [mute,ite_eq_right h]
  exact Equiv.swap_apply_of_ne_of_ne (fun he => hi ⟨x,he⟩) (fun he => hi (H.outer i h ⟨x,he⟩))

end Dyson.Core.Boundary
