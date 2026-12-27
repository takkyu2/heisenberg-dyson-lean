module
public import Dyson.Core.Bridge.Clear

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}


abbrev Ticket (L : ℕ) := Finset (Site L) × Finset (Site L)

def stack (S T : Ticket L) : Ticket L := (S.1 ∪ T.1,S.2 ∪ T.2)

def unitAt (d n : ℕ) := d*stride n
def rangeAt (d n : ℕ) := 20*unitAt d n

def book (d : ℕ) : ℕ → Site L → Finset (Ticket L)
  | 0, x => insert (∅,{x}) (((ball x 41).powersetCard 6).image fun S => (S,∅))
  | n+1, x => (ball x (rangeAt d (n+1))).biUnion fun y =>
      (book d n x ×ˢ book d n y).image fun t => stack t.1 t.2

def Apart (d : ℕ) (S : Finset (Site L)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬Near x y (2*d+1)

def Tally (d n : ℕ) (S : Ticket L) :=
  S.1.card + 6*S.2.card = 6*2^n ∧ Sparse S.1 ∧ Apart d S.2

def Enters (x : Site L) (d n : ℕ) (S : Ticket L) :=
  S.1 ⊆ ball x (2*rangeAt d n) ∧ S.2 ⊆ ball x (2*rangeAt d n)

theorem unit_growth (d n : ℕ) : 1000*unitAt d n ≤ unitAt d (n+1) := by
  unfold unitAt; rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (stride_succ n)

theorem unit_size (d n : ℕ) : d ≤ unitAt d n := Nat.le_mul_of_pos_right _ (stride_ge n)

theorem unit_stride (hd : 0 < d) (n : ℕ) : stride n ≤ unitAt d n := Nat.le_mul_of_pos_left _ hd

variable {S T : Finset (Site L)} {G H : Ticket L}

omit [NeZero L] in
theorem gap_far (hx : S ⊆ ball x (2*rangeAt d n)) (hy : T ⊆ ball y (2*rangeAt d n))
    (hxy : ¬Near x y (9*unitAt d (n+1))) {i j : Site L} (hi : i ∈ S) (hj : j ∈ T)
    (hn : Near i j r) : 4*unitAt d (n+1) < r := by
  have ht := (mem_ball.mp (hx hi)).trans (hn.trans (mem_ball.mp (hy hj)).symm)
  by_contra! hr
  exact hxy (ht.mono (by unfold rangeAt; have := unit_growth d n; omega))

omit [NeZero L] in
theorem gap_disjoint (hx : S ⊆ ball x (2*rangeAt d n)) (hy : T ⊆ ball y (2*rangeAt d n))
    (hxy : ¬Near x y (9*unitAt d (n+1))) : Disjoint S T :=
  disjoint_left.mpr fun i hi hj => by
    have := gap_far hx hy hxy hi hj (Near.self _ 0); omega

omit [NeZero L] in
theorem gap_sparse (hd : 0 < d)
    (hx : S ⊆ ball x (2*rangeAt d n)) (hy : T ⊆ ball y (2*rangeAt d n))
    (hxy : ¬Near x y (9*unitAt d (n+1))) (hs : S.card ≤ 6*2^n) (ht : T.card ≤ 6*2^n)
    (hs' : Sparse S) (ht' : Sparse T) : Sparse (S ∪ T) := by
  intro a j
  rw [union_inter_distrib_right]
  by_cases h1 : (S ∩ ball a (2^j)).Nonempty
  · by_cases h2 : (T ∩ ball a (2^j)).Nonempty
    · obtain ⟨i,hi⟩ := h1
      obtain ⟨k,hk⟩ := h2
      obtain ⟨ha,hi⟩ := mem_inter.mp hi
      obtain ⟨hb,hk⟩ := mem_inter.mp hk
      have hg := gap_far hx hy hxy ha hb ((mem_ball.mp hi).symm.trans (mem_ball.mp hk))
      have hr : (2:ℕ)^(128*(n+1)) ≤ 2^j := (unit_stride hd (n+1)).trans (by omega)
      have he := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hr
      have hu : (2:ℕ)^(n+1) ≤ 2^(j/64) := pow_le_pow_right₀ (by decide) (by omega)
      apply (card_union_le _ _).trans
      have h3 := (card_le_card (inter_subset_left (s₁ := S) (s₂ := ball a (2^j)))).trans hs
      have h4 := (card_le_card (inter_subset_left (s₁ := T) (s₂ := ball a (2^j)))).trans ht
      rw [pow_succ] at hu; omega
    · rw [not_nonempty_iff_eq_empty.mp h2,union_empty]; exact hs' a j
  · rw [not_nonempty_iff_eq_empty.mp h1,empty_union]; exact ht' a j

omit [NeZero L] in
theorem tally_stack (hd : 0 < d) (hx : Enters x d n G) (hy : Enters y d n H)
    (hxy : ¬Near x y (9*unitAt d (n+1))) (hg : Tally d n G) (hh : Tally d n H) :
    Tally d (n+1) (stack G H) := by
  obtain ⟨hc,hs,hp⟩ := hg
  obtain ⟨hc',hs',hp'⟩ := hh
  refine ⟨?_,gap_sparse hd hx.1 hy.1 hxy (by omega) (by omega) hs hs',?_⟩
  · simp only [stack,card_union_of_disjoint (gap_disjoint hx.1 hy.1 hxy),
      card_union_of_disjoint (gap_disjoint hx.2 hy.2 hxy),pow_succ]
    omega
  intro i hi j hj hn
  have ht := unit_size d (n+1)
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hp _ hi _ hj hn
  · intro he; have := gap_far hx.2 hy.2 hxy hi hj he; omega
  · intro he; have := gap_far hx.2 hy.2 hxy hj hi he.symm; omega
  exact hp' _ hi _ hj hn

omit [NeZero L] in
theorem enter_stack (hx : Enters x d n G) (hy : Enters y d n H)
    (hxy : Near x y (rangeAt d (n+1))) :
    Enters x d (n+1) (stack G H) := by
  have ht : 2*rangeAt d n ≤ rangeAt d (n+1) := by
    unfold rangeAt; have := unit_growth d n; omega
  have he {S T : Finset (Site L)} (h : S ⊆ ball x (2*rangeAt d n))
      (k : T ⊆ ball y (2*rangeAt d n)) :
      S ∪ T ⊆ ball x (2*rangeAt d (n+1)) :=
    union_subset (h.trans (ball_mono _ (by omega)))
      (fun i hi => (hxy.trans (mem_ball.mp (k hi))).mono (by omega))
  exact ⟨he hx.1 hy.1,he hx.2 hy.2⟩

omit [NeZero L] in
theorem book_stack (hx : G ∈ book d n x) (hy : H ∈ book d n y)
    (hxy : Near x y (rangeAt d (n+1))) :
    stack G H ∈ book d (n+1) x := by
  rw [book]
  exact mem_biUnion.mpr ⟨y,hxy,mem_image.mpr ⟨(G,H),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩

end Dyson.Core.Bridge
