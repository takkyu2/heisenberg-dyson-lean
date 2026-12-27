module
public import Dyson.Core.Arch.Audit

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


def miss (p : ℝ) (d j : ℕ) (l u : Strip L) (B : Finset (Site L)) (x : Site L) :=
  ∃ G ∈ casesAt d j x, ValidTicket B p d l u G

def misses (p : ℝ) (d j : ℕ) (l u : Strip L) (B : Finset (Site L)) :=
  univ.filter (miss p d j l u B)

def avoid (d N : ℕ) (G : Ticket L) :=
  (union G).biUnion (fun x => ball x (5*rangeAt d (N+2)))

theorem remote (hd' : 0 < d) (hx : x ∉ avoid d N G) (hh : H ∈ casesAt d j x) (hj : j ≤ N) :
    Remote G H (rangeAt d N) := by
  obtain ⟨-,_,hh₁,hh₂⟩ := mem_filter.mp hh
  intro i hi y hy hn
  have ht : Near x y (2*rangeAt d (j+2)) := mem_ball.mp
    ((union_subset hh₁ hh₂) hy)
  have ha := range_mono d (show j+2 ≤ N+2 by omega)
  have hb := range_jump d N
  have hc := range_mono d (show N+1 ≤ N+2 by omega)
  have hd : 0 < rangeAt d (N+2) := lt_of_lt_of_le (by positivity) (range_power hd' _)
  exact hx (mem_biUnion.mpr ⟨i,hi,(hn.trans ht.symm).mono (by omega)⟩)

def share (j : ℕ) := 1/(8*(2:ℝ)^j)
def Many (t w : Ω → Strip L) (p : ℝ) (d j : ℕ) : Event L Ω := fun i B =>
  2*share j*Fintype.card (Site L) ≤ (misses p d j (t i) (w i) B).card

def room (d N : ℕ) := (6:ℝ)*2^(2*N)*vol (5*rangeAt d (N+2))

theorem avoid_bound (hg : Scale d m G) (hm : m ≤ 2^(2*N)) :
    ((avoid d N G).card:ℝ) ≤ room d N := by
  let D := 5*rangeAt d (N+2)
  have ht := card_biUnion_le (s := union G) (t := fun x => ball x D)
  apply le_trans (Nat.cast_le.mpr ht)
  rw [Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun x _ => card_ball x D)).trans
  rw [nsmul_eq_mul,room]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg.count.trans (Nat.mul_le_mul_left 6 hm))
    (vol_pos _).le

theorem count_bound {X : Event L Ω} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (Y : Site L → Event L Ω) (hh : ∀ i B, X i B →
      δ ≤ ((univ.filter (fun x => Y x i B)).card:ℝ)) :
    δ*Bridge.prob a z X ≤ ∑ x, Bridge.prob a z (Y x) := by
  unfold Bridge.prob
  rw [← assess_scale,← assess_sum]
  apply assess_mono _ _ hz
  intro i B _
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  split
  next h => simpa using hh i B h
  simp

theorem stack_valid (h : ValidTicket B p d l u G) (k : ValidTicket B p d l u H) :
    ValidTicket B p d l u (stack G H) := by
  refine ⟨union_subset h.1 k.1,fun i hi => ?_⟩
  exact (mem_union.mp hi).elim (h.2 i) (k.2 i)

end Dyson.Core.Arch
