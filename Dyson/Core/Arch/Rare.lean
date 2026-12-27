module
public import Dyson.Core.Arch.More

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


def fail (A : Finset (Site L) → Prop) (t w : Ω → Strip L) (p : ℝ) (d N : ℕ) :
    Event L Ω := fun i B => A B ∧ (∃ j ≤ N, Many t w p d j i B)

def crack (A : Finset (Site L) → Prop) (t w : Ω → Strip L) (p : ℝ) (d N : ℕ) :
    Event L Ω := fun i B => A B ∧ ∃ x, Signed B p d (t i) (w i) N x

def safeRate (N : ℕ) := (1/2:ℝ)^(2^N)

theorem Check.fail (h : Check a z p d N t w A ρ) (ht : (tax d:ℝ)*ρ^27 ≤ 1/16)
    (hc : room d N ≤ share N*Fintype.card (Site L)) :
    Bridge.prob a z (Arch.fail A t w p d N) ≤ ((N:ℝ)+1)*safeRate N := by
  apply (prob_union h.field (range (N+1)) (fun j i B => A B ∧ Many t w p d j i B)
    (by rintro i B ⟨ha,j,hj,hb⟩; exact ⟨j,mem_range.mpr (by omega),ha,hb⟩)).trans
  have hh (j) (hj : j ∈ range (N+1)) :
      Bridge.prob a z (fun i B => A B ∧ Many t w p d j i B) ≤ safeRate N := by
    have hm : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
    have hu : room d N ≤ share j*Fintype.card (Site L) := by
      apply hc.trans; unfold share; gcongr; norm_num
    have he : 0+2^N*2^j ≤ 2^(2*N) := by
      rw [zero_add,← pow_add]
      exact pow_le_pow_right₀ (by decide) (by omega)
    apply le_trans _ ((step h (Scale.empty d) ht hu hm he).trans_eq (by simp [safeRate]))
    apply prob_mono h.field
    exact fun i B hb => ⟨⟨hb.1,by simp [ValidTicket]⟩,hb.2⟩
  simpa using sum_le_card_nsmul _ _ _ hh

theorem Check.crack (h : Check a z p d N t w A ρ) (ht : (tax d:ℝ)*ρ^27 ≤ 1/16) :
    Bridge.prob a z (Arch.crack A t w p d N) ≤ Fintype.card (Site L)*safeRate N := by
  apply (prob_union h.field univ (fun x i B => A B ∧ Signed B p d (t i) (w i) N x)
    (by rintro i B ⟨ha,x,hx⟩; exact ⟨x,mem_univ _,ha,hx⟩)).trans
  have hh (x : Site L) (_ : x ∈ univ) :
      Bridge.prob a z (fun i B => A B ∧ Signed B p d (t i) (w i) N x) ≤ safeRate N := by
    let U := (book d N x).filter (Scale d (2^N))
    apply (prob_union h.field U (ok A t w p d) (by
      rintro i B ⟨ha,G,hg,_,hc,hv⟩;exact ⟨G,mem_filter.mpr ⟨hg,hc⟩,ha,hv⟩)).trans
    have ha := h.wide
    have hp : 2^N ≤ 2^(2*N) := pow_le_pow_right₀ (by decide) (by omega)
    have hb : U.card ≤ tax d ^ (2^N) := (card_filter_le _ _).trans (book_bound (by omega) _ _)
    apply (sum_le_card_nsmul _ _ _ (fun G hG => h.ticket hp (mem_filter.mp hG).2)).trans
    rw [nsmul_eq_mul,safeRate]
    apply le_trans _ (pow_le_pow_left₀ (by have := h.small.1; positivity :
      0 ≤ (tax d:ℝ)*ρ^27) (ht.trans (by norm_num : (1:ℝ)/16 ≤ 1/2)) (2^N))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by have := h.small.1; positivity)
  simpa using sum_le_card_nsmul _ _ _ hh

end Dyson.Core.Arch
