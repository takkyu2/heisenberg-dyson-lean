module
public import Dyson.Core.Relax.Area

@[expose] public section
noncomputable section
namespace Dyson.Core.Arch
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L : ℕ} [NeZero L] {d n m j k N : ℕ}
variable {B : Finset (Site L)} {x y : Site L} {p b s z ρ δ : ℝ} {l u : Strip L}
variable {F G H : Ticket L} {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω}
variable {t w : Ω → Strip L} {A : Finset (Site L) → Prop}
attribute [local irreducible] book choices
set_option exponentiation.threshold 600


def Scale (d m : ℕ) (G : Ticket L) :=
  G.1.card+6*G.2.card=6*m ∧ Sparse G.1 ∧ Apart d G.2

def union (G : Ticket L) := G.1 ∪ G.2

def Remote (G H : Ticket L) (r : ℕ) :=
  ∀ x ∈ union G, ∀ y ∈ union H, ¬ Near x y (2*r+1)

theorem Scale.empty (d : ℕ) : Scale (L:=L) d 0 (∅,∅) :=
  ⟨by simp,sparse_six (by simp),by simp [Apart]⟩

theorem Scale.count (hg : Scale d m G) : (union G).card ≤ 6*m :=
  (card_union_le _ _).trans (by have := hg.1;omega)

theorem combine (hg : Scale d m G) (hh : Scale d n H)
    (hr : Remote G H (rangeAt d N)) (hd : 0 < d) (hl : m+n ≤ 2^(2*N)) :
    Scale d (m+n) (stack G H) := by
  have h₁ : ∀ x ∈ G.1, ∀ y ∈ H.1, ¬ Near x y (2*rangeAt d N+1) :=
    fun x hx y hy => hr x (mem_union_left _ hx) y (mem_union_left _ hy)
  have h₂ : ∀ x ∈ G.2, ∀ y ∈ H.2, ¬ Near x y (2*rangeAt d N+1) :=
    fun x hx y hy => hr x (mem_union_right _ hx) y (mem_union_right _ hy)
  have hA : Disjoint G.1 H.1 := disjoint_left.mpr fun i hi hj => h₁ i hi i hj (Near.self _ _)
  have hB : Disjoint G.2 H.2 := disjoint_left.mpr fun i hi hj => h₂ i hi i hj (Near.self _ _)
  obtain ⟨hc,hs,hp⟩ := hg
  obtain ⟨hc',hs',hp'⟩ := hh
  simp only [Scale,stack,card_union_of_disjoint hA,card_union_of_disjoint hB]
  refine ⟨by omega,?_,?_⟩
  · intro a j
    rw [union_inter_distrib_right]
    by_cases h : (G.1 ∩ ball a (2^j)).Nonempty
    · by_cases h' : (H.1 ∩ ball a (2^j)).Nonempty
      · obtain ⟨i,hi⟩ := h
        obtain ⟨k,hk⟩ := h'
        obtain ⟨hi,hi'⟩ := mem_inter.mp hi
        obtain ⟨hk,hk'⟩ := mem_inter.mp hk
        have he : rangeAt d N < 2^j := by
          by_contra! hn
          exact h₁ i hi k hk (((mem_ball.mp hi').symm.trans (mem_ball.mp hk')).mono (by omega))
        have hb := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
          (show (2:ℕ)^(128*N)<2^j from (unit_stride hd N).trans_lt
            (by unfold rangeAt at he;omega))
        have ht := hl.trans (pow_le_pow_right₀ (by decide) (by omega : 2*N ≤ j/64))
        apply (card_union_le _ _).trans
        have hm := card_le_card (inter_subset_left (s₁:=G.1) (s₂:=ball a (2^j)))
        have hm' := card_le_card (inter_subset_left (s₁:=H.1) (s₂:=ball a (2^j)))
        omega
      rw [not_nonempty_iff_eq_empty.mp h',union_empty]; exact hs a j
    rw [not_nonempty_iff_eq_empty.mp h,empty_union];exact hs' a j
  intro i hi j hj hn
  have ht := unit_size d N
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hp _ hi _ hj hn
  · exact fun he => h₂ i hi j hj (he.mono (by unfold rangeAt;omega))
  · exact fun he => h₂ j hj i hi (he.symm.mono (by unfold rangeAt;omega))
  exact hp' _ hi _ hj hn

end Dyson.Core.Arch
