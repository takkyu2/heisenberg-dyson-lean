module
public import Dyson.Core.Bridge.Barrier
public import Dyson.Core.Bridge.Contact
public import Dyson.Core.Bridge.Speed

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

variable {l u v : Strip L} {g : Edge L × Bool} {n r : ℕ}

theorem act_full (p : ℝ) (B : Finset (Site L)) (g : Edge L × Bool) :
    Full (act p B g) := by
  intro x
  unfold act pick mixSwap blend
  split_ifs <;> simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    route,Matrix.one_apply]

theorem carry_full (p : ℝ) (B : Finset (Site L)) (l : Strip L) :
    Full (carry p B l) := by
  induction l generalizing B with
  | nil => exact Full.one
  | cons g l ih => rw [carry]; exact (act_full _ _ _).product (ih _)

def Adj (x y : Site L) := x = y ∨ ∃ e : Edge L, (e.1 = x ∧ tip e = y) ∨ (e.1 = y ∧ tip e = x)

omit [NeZero L] in
theorem act_adj (h : act p B g x y ≠ 0) : Adj x y := by
  by_cases he : x = y
  · exact .inl he
  have ht : Equiv.swap g.1.1 (tip g.1) x = y := by
    by_contra hn
    unfold act pick mixSwap blend at h
    split_ifs at h <;> simp [route,Matrix.one_apply_ne he,hn] at h
  refine Or.inr ⟨g.1,?_⟩
  by_cases h1 : x = g.1.1
  · rw [h1,Equiv.swap_apply_left] at ht
    exact .inl ⟨h1.symm,ht⟩
  by_cases h2 : x = tip g.1
  · rw [h2,Equiv.swap_apply_right] at ht
    exact .inr ⟨ht,h2.symm⟩
  exact (he ((Equiv.swap_apply_of_ne_of_ne h1 h2).symm.trans ht)).elim

def Border (A D : Finset (Site L)) := ∀ i ∈ A, ∀ j, Adj i j → j ∈ A ∨ j ∈ D

def Screen (p : ℝ) (B D : Finset (Site L)) (l : Strip L)
    (f : Site L → ℝ) (c ε : ℝ) :=
  ∀ a b, l = a++b → ∀ j ∈ D, j ∉ stopAt B a →
    |(carry p (stopAt B a) b *ᵥ f) j - c| ≤ ε

variable {D A : Finset (Site L)} {f : Site L → ℝ} {c ε : ℝ}

theorem Screen.tail (h : Screen p B D (g::l) f c ε) :
    Screen p (advance B g) D l f c ε :=
  fun a b he => h (g::a) b (congrArg (g :: ·) he)

theorem Screen.bound (h : Screen p B D l f c ε) (j : Site L) (hj : j ∈ D) (hb : j ∉ B) :
    |(carry p B l *ᵥ f) j - c| ≤ ε := h [] l rfl j hj hb

theorem Screen.stop (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : Screen p B D l f c ε) (hb : Border A D) (hx : x ∈ A) (hx' : x ∉ B) :
    spill c ε ((carry p B l *ᵥ f) x) ≤
      (carry p B l *ᵥ cut (stopAt B l) A c ε f) x := by
  induction l generalizing B x with
  | nil =>
    rw [carry,Matrix.one_mulVec,Matrix.one_mulVec,cut]
    exact le_of_eq (ite_eq_left (show x ∈ A ∧ x ∉ stopAt B [] from ⟨hx,hx'⟩)).symm
  | cons g l ih =>
    rw [carry,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have he : Flow B (advance B g) (act p B g) := by
      have ht := (pick_env hp g.1.1 (tip g.1)).flow B g.2
      rw [next_switch] at ht; exact ht
    have hu := (carry_flow hp (advance B g) l).pos (cut_pos (stopAt B (g::l)) A c ε f)
    refine spill_average he.forward (act_full _ _ _) hu ?_
    intro j hj
    have hj' : j ∉ advance B g := fun hk => hx' ((he.across x j hj).mpr hk)
    rcases hb x hx j (act_adj hj) with ha|hd
    · exact ih h.tail ha hj'
    rw [spill_iff (hu _)]
    exact (h.tail.bound j hd hj').trans (le_add_of_nonneg_right (hu _))

theorem Screen.control (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : Screen p B D l (profile B z (carry p B l) f) c ε)
    (hb : Border A D) (hc : |c| ≤ 1) (hε : 0 ≤ ε)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hf : ∀ i, |f i| ≤ 1)
    (ht : stopAt B l = B) (hx : x ∈ A) (hx' : x ∉ B) :
    |profile B z (carry p B l) f x - c| ≤ ε +
      2*(1-z)*(∑ j ∈ A, res B z (carry p B l) j j) := by
  have hk := carry_flow hp B l
  rw [ht] at hk
  exact localized hk hz hc hε hf
    (fun i hi hi' => by simpa only [ht] using h.stop hp hb hi hi') hx hx'

end Dyson.Core.Bridge
