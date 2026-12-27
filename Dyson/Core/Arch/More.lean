module
public import Dyson.Core.Arch.Count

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


def need (A : Finset (Site L) → Prop) (t w : Ω → Strip L) (p : ℝ) (d j : ℕ)
    (G : Ticket L) : Event L Ω := fun i B => ok A t w p d G i B ∧ Many t w p d j i B

def possible (d N j : ℕ) (G : Ticket L) (x : Site L) :=
  (casesAt d j x).filter (fun _ => x ∉ avoid d N G)

theorem more (h : Check a z p d N t w A ρ) (hg : Scale d m G) (hm : m ≤ 2^(2*N))
    (hc : room d N ≤ share j*Fintype.card (Site L)) :
    share j*Fintype.card (Site L)*Bridge.prob a z (need A t w p d j G) ≤
    ∑ x, ∑ H ∈ possible d N j G x, Bridge.prob a z (need A t w p d j (stack G H)) := by
  let Y : Site L → Event L Ω := fun x i B =>
    ∃ H ∈ possible d N j G x, need A t w p d j (stack G H) i B
  apply le_trans _ (sum_le_sum (fun x _ => prob_union (X:=Y x) h.field (possible d N j G x)
    (fun H => need A t w p d j (stack G H)) (fun _ _ h => h)))
  apply count_bound h.field
  rintro i B ⟨⟨ha,hi⟩,hm'⟩
  have he : misses p d j (t i) (w i) B ⊆
      univ.filter (fun x => Y x i B) ∪ avoid d N G := by
    intro x hx
    by_cases h : x ∈ avoid d N G
    · exact mem_union_right _ h
    obtain ⟨-,H,hh,hv⟩ := mem_filter.mp hx
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      H,mem_filter.mpr ⟨hh,h⟩,⟨ha,stack_valid hi hv⟩,hm'⟩)
  have hh := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  unfold Many at hm'
  have ht := (hm'.trans hh).trans (add_le_add le_rfl ((avoid_bound hg hm).trans hc))
  rw [mul_assoc,two_mul] at ht
  convert le_of_add_le_add_right ht using 3
  ext x
  simp

theorem cheap (hs : 0 ≤ ρ) (ht : (tax d:ℝ)*ρ^27 ≤ 1/16) (j : ℕ) :
    ((tax d:ℝ)*ρ^27)^(2^j) ≤ share j*(1/2) := by
  apply (pow_le_pow_left₀ (by positivity) ht (2^j)).trans
  apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) Nat.lt_two_pow_self).trans
  rw [pow_succ,share,one_div,inv_pow]
  have he : (2:ℝ)^j ≤ 16^j := by gcongr;norm_num
  field_simp;linarith

theorem step (h : Check a z p d N t w A ρ) (hg : Scale d m G)
    (ht : (tax d:ℝ)*ρ^27 ≤ 1/16) (hc : room d N ≤ share j*Fintype.card (Site L))
    (hj : j ≤ N) (hk : m+k*2^j ≤ 2^(2*N)) :
    Bridge.prob a z (need A t w p d j G) ≤ (ρ^27)^m * (1/2)^k := by
  induction k generalizing m G with
  | zero =>
    rw [pow_zero,mul_one]
    exact (prob_mono h.field (fun _ _ h => h.1)).trans (h.ticket (by omega) hg)
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    have hd : 0 < d := by have := h.wide;omega
    have hb (x : Site L) : ∑ H ∈ possible d N j G x,
        Bridge.prob a z (need A t w p d j (stack G H)) ≤
        (tax d:ℝ)^(2^j) * ((ρ^27)^(m+2^j)*(1/2)^k) := by
      have hh (H) (hH : H ∈ possible d N j G x) : Bridge.prob a z
          (need A t w p d j (stack G H)) ≤ (ρ^27)^(m+2^j)*(1/2)^k := by
        obtain ⟨he,hf⟩ := mem_filter.mp hH
        exact ih (combine hg (mem_filter.mp he).2.1 (remote hd hf he hj) hd (by omega)) (by omega)
      apply (sum_le_card_nsmul _ _ _ hh).trans
      rw [nsmul_eq_mul]
      have he : (possible d N j G x).card ≤ tax d ^ (2^j) :=
        (card_filter_le _ _).trans (cases_bound hd x j)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by have := h.small.1; positivity)
    have hh := (more h hg ((Nat.le_add_right _ _).trans hk) hc).trans (sum_le_sum fun x _ => hb x)
    rw [sum_const,nsmul_eq_mul,card_univ,pow_add] at hh
    have hp : (0:ℝ) < share j*Fintype.card (Site L) := by unfold share; positivity
    apply le_of_mul_le_mul_left _ hp
    apply hh.trans
    rw [pow_succ (1/2:ℝ)]
    have hw := mul_le_mul_of_nonneg_left (cheap h.small.1 ht j)
      (by have := h.small.1;positivity : 0 ≤ Fintype.card (Site L) * ((ρ^27)^m*(1/2:ℝ)^k))
    rw [mul_pow] at hw
    linarith

end Dyson.Core.Arch
