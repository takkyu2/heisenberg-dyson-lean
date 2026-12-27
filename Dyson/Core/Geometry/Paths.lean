module
public import Mathlib

/-! Paths on the lifted cubic lattice, including the initial vertex. -/

@[expose] public section
namespace Dyson.Core.Geometry
open Finset

abbrev Point := Fin 3 → ℤ
abbrev Region := Point → Prop
abbrev Link := Point → Point → Prop

def near (x y : Point) (r : ℕ) :=
  ∀ i, x i ≤ y i + r ∧ y i ≤ x i + r

def box (x : Point) (r : ℕ) : Region := fun y => near x y r

def close (r : ℕ) : Link := fun x y => near x y r

def step (x y : Point) :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧ (x i + 1 = y i ∨ y i + 1 = x i)

def between (x y z : Point) :=
  ∀ i, (x i ≤ z i ∧ z i ≤ y i) ∨ (y i ≤ z i ∧ z i ≤ x i)

variable {x y z w : Point} {r s : ℕ}

@[simp] theorem near_self (x : Point) (r : ℕ) : near x x r := by
  intro i; omega

theorem near.symm (h : near x y r) : near y x r := fun i => (h i).symm

theorem near.mono (h : near x y r) (hrs : r ≤ s) : near x y s := by
  intro i; have := h i; omega

theorem near.trans (h : near x y r) (k : near y z s) : near x z (r+s) := by
  intro i; have := h i; have := k i; omega

theorem near.mid (h : near x y r) (k : near x z r) (h' : between y z w) : near x w r := by
  intro i; have := h i; have := k i; have := h' i; omega

theorem step.symm (h : step x y) : step y x := by
  obtain ⟨i,h,k⟩ := h
  exact ⟨i,fun j hj => (h _ hj).symm,k.symm⟩

theorem step.short (h : step x y) : near x y 1 := by
  obtain ⟨i,h,k⟩ := h
  intro j
  by_cases he : j = i
  · subst j; omega
  · have := h j he; omega

theorem between.symm (h : between x y z) : between y x z := fun i => (h i).symm

theorem between.left (x y : Point) : between x y x := by
  intro i; omega

theorem between.right (x y : Point) : between x y y := (between.left _ _).symm

theorem between.sub (h : between x y z) (k : between z y w) : between x y w := by
  intro i; have := h i; have := k i; omega

inductive Path (R : Link) (A : Region) (x : Point) : Point → Prop
  | start (h : A x) : Path R A x x
  | more {y z : Point} (p : Path R A x y) (e : R y z) (h : A z) : Path R A x z

abbrev Walk := Path step

variable {R S : Link} {A B : Region}

theorem Path.first (h : Path R A x y) : A x := by
  induction h with
  | start hx => exact hx
  | more _ _ _ ih => exact ih

theorem Path.last (h : Path R A x y) : A y := by cases h <;> assumption

theorem Path.trans (h : Path R A x y) (k : Path R A y z) : Path R A x z := by
  induction k with
  | start => exact h
  | more _ e h' ih => exact ih.more e h'

theorem Path.reverse (h : Path R A x y) (hr : ∀ x y, R x y → R y x) : Path R A y x := by
  induction h with
  | start hx => exact .start hx
  | more p e hy ih => exact ((Path.start hy).more (hr _ _ e) p.last).trans ih

theorem Walk.back (h : Walk A x y) : Walk A y x := h.reverse (fun _ _ e => e.symm)

theorem Path.apply (h : Path R A x y) (f : Point → Point) (e : ∀ x y, R x y → S (f x) (f y))
    (m : ∀ x, A x → B (f x)) : Path S B (f x) (f y) := by
  induction h with
  | start hx => exact .start (m _ hx)
  | more _ he hx ih => exact ih.more (e _ _ he) (m _ hx)

theorem Path.mono (h : Path R A x y) (m : ∀ x, A x → B x) : Path R B x y :=
  h.apply id (fun _ _ e => e) m

theorem Path.constant {β : Type} (h : Path R A x y) (f : Point → β)
    (he : ∀ i j, A i → A j → R i j → f i = f j) : f x = f y := by
  induction h with
  | start => rfl
  | more p e h ih => exact ih.trans (he _ _ p.last h e)

theorem Path.cross (h : Path R A x y) (hx : B x) (hy : ¬B y) :
    ∃ a b, A a ∧ A b ∧ B a ∧ ¬B b ∧ R a b := by
  induction h with
  | start => contradiction
  | @more v w p e h ih =>
    by_cases hv : B v
    · exact ⟨v,w,p.last,h,hv,hy,e⟩
    · exact ih hv

theorem Path.initial (h : Path R A x y) (hx : B x) (hy : ¬B y) :
    ∃ a b, Path R (fun v => A v ∧ B v) x a ∧ R a b ∧ A b ∧ ¬B b := by
  suffices Path R (fun v => A v ∧ B v) x y ∨
      (∃ a b, Path R (fun v => A v ∧ B v) x a ∧ R a b ∧ A b ∧ ¬B b) by
    exact this.resolve_left (fun p => hy p.last.2)
  clear hy
  induction h with
  | start ha => exact .inl (.start ⟨ha,hx⟩)
  | @more v w p e h ih =>
    rcases ih with hp|hp
    · by_cases hw : B w
      · exact .inl (hp.more e ⟨h,hw⟩)
      · exact .inr ⟨v,w,hp,e,h,hw⟩
    · exact .inr hp

end Dyson.Core.Geometry
