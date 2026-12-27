module
public import Dyson.Core.Arch.Sparse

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


structure Check (a : Trial (Site L) Ω) (z p : ℝ) (d N : ℕ)
    (t w : Ω → Strip L) (A : Finset (Site L) → Prop) (ρ : ℝ) : Prop where
  field : z ∈ Set.Icc (0:ℝ) 1
  small : ρ ∈ Set.Icc (0:ℝ) 1
  wide : 100 ≤ d
  scatter : ∀ S, S.Nonempty → Sparse S → S.card ≤ 6*2^(2*N) →
    Bridge.prob a z (fun _ B => A B ∧ S ⊆ B) ≤ (ρ^6)^S.card
  alarms : ∀ S, Apart d S →
    Bridge.prob a z (fun r _ => ∀ x ∈ S, Alarm p d (t r) (w r) x) ≤ (ρ^108)^S.card

def ok (A : Finset (Site L) → Prop) (t w : Ω → Strip L) (p : ℝ) (d : ℕ)
    (G : Ticket L) : Event L Ω := fun i B => A B ∧ ValidTicket B p d (t i) (w i) G

theorem Check.ticket (h : Check a z p d N t w A ρ) (hm : m ≤ 2^(2*N)) (hg : Scale d m G) :
    Bridge.prob a z (ok A t w p d G) ≤ (ρ^27)^m := by
  obtain ⟨hc,hs,hp⟩ := hg
  by_cases hh : m ≤ 4*G.2.card
  · refine (prob_mono h.field (fun _ _ h => h.2.2)).trans ((h.alarms G.2 hp).trans ?_)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one h.small.1 h.small.2 (by omega)
  have hu := h.scatter _ (card_pos.mp (by omega : 0 < G.1.card)) hs (by omega)
  refine (prob_mono h.field (Y := fun _ B => A B ∧ G.1 ⊆ B)
    (fun _ _ h => ⟨h.1,h.2.1⟩)).trans (hu.trans ?_)
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_of_le_one h.small.1 h.small.2 (by omega)

def casesAt (d j : ℕ) (x : Site L) :=
  ((ball x (rangeAt d (j+2))).biUnion fun y => book d j y).filter
    (fun G => Scale d (2^j) G ∧ Enters x d (j+2) G)

theorem range_mono (d : ℕ) (hj : j ≤ N) : rangeAt d j ≤ rangeAt d N := by
  unfold rangeAt unitAt stride;gcongr

theorem range_jump (d j : ℕ) : 24*rangeAt d j ≤ rangeAt d (j+1) := by
  unfold rangeAt;have := unit_growth d j;omega

theorem cases_bound (hd : 0 < d) (x : Site L) (j : ℕ) :
    (casesAt d j x).card ≤ tax d^(2^j) := by
  apply le_of_mul_le_mul_right _ (credit_pos hd j)
  apply le_trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans card_biUnion_le))
  rw [Finset.sum_mul,mul_comm _ (credit d j)]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun y _ => book_size hd y j))
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (options hd x (j+2))

theorem caseAt (hh : Fails B p d l u x n) (hd : 100 ≤ d) (hl : 3*n < L)
    (hb : rangeAt d j ≤ n) (ht : n < rangeAt d (j+1)) :
    ∃ G ∈ casesAt d j x, ValidTicket B p d l u G := by
  obtain ⟨y,hy,G,hg,he,hc,hv⟩ := hh.signed hd hl hb
  have hx : Near x y (rangeAt d (j+2)) :=
    (mem_ball.mp hy).mono ((Nat.mul_le_mul_left 24 ht.le).trans (range_jump d (j+1)))
  have hp := range_jump d j
  have hp' : 24*rangeAt d (j+1) ≤ rangeAt d (j+2) := range_jump d (j+1)
  refine ⟨G,mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hx,hg⟩,hc,?_,?_⟩,hv⟩
  · exact fun i hi => (hx.trans (mem_ball.mp (he.1 hi))).mono (by omega)
  exact fun i hi => (hx.trans (mem_ball.mp (he.2 hi))).mono (by omega)

end Dyson.Core.Arch
