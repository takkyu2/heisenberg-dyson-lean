module
public import Dyson.Ramp.Extract
public import Dyson.Core.Shelves.Depth

@[expose] public section
noncomputable section
namespace Dyson.Ramp
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Rotation (Slow)
open Dyson.Speed
open Dyson.Growth Dyson.Census
open Dyson.Alarm (Quiet Rings Cooled)
open Dyson.Core.Bridge (Thin Ticket Tally Enters Apart book unitAt unit_growth unit_size rangeAt
  range_choice range_power stack book_stack enter_stack tally_stack tax)
open Dyson.Core.Arch (casesAt range_jump range_mono cases_bound safeRate)
open Dyson.Core.Dilute (Bracket Pinned)
open Dyson.Core.Bridge (Tower Tall)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {G₁ G₂ : Ticket L} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}

theorem one_mono {P Q : Prop} (h : P → Q) : one P ≤ one Q := by
  unfold Ledger.one;split_ifs <;> norm_num;tauto

theorem ticket (hs : Base s) (hu : Short g) (hp : SparseLaw g hh)
    (hl : ((2:ℕ)^n)^128 ≤ L) (hg : Tally (width s) n G₁) :
    g.lot hh (fun a => one (ValidTicket g a G₁)) ≤ (cut s ^ 27)^(2^n) := by
  obtain ⟨hc,hS,hA⟩ := hg
  have he : cut s ≤ 1 := hs.low.2.trans (by norm_num)
  by_cases hf : 2^n ≤ 4*G₁.2.card
  · apply le_trans _ ((hu.rings hs hh hA).trans ?_)
    · apply Avg.mono;intro a;exact one_mono fun h => h.2
    rw [← pow_mul,← pow_mul];exact pow_le_pow_of_le_one hs.low.1.le he (by omega)
  have ht : G₁.1.card^128 ≤ 6^128*L := by
    apply (Nat.pow_le_pow_left (show G₁.1.card ≤ 6*2^n by omega) 128).trans
    rw [mul_pow];exact Nat.mul_le_mul_left _ hl
  apply le_trans _ ((hp _ (card_pos.mp (by omega : 0 < G₁.1.card)) hS ht).trans ?_)
  · apply Avg.mono;intro a;exact one_mono fun h => h.1
  rw [← pow_mul,← pow_mul];exact pow_le_pow_of_le_one hs.low.1.le he (by omega)

def miss (g : Grid L s) (a : Play L) (j : ℕ) (x : Site L) :=
  ∃ G ∈ casesAt (width s) j x, ValidTicket g a G

theorem miss_bound (hs : Base s) (hu : Short g) (hp : SparseLaw g hh)
    (hl : rangeAt (width s) j ≤ L) (x : Site L) :
    g.lot hh (fun a => one (miss g a j x)) ≤ safeRate j := by
  have hd := hs.wide
  have he : 0 < width s := by omega
  have ht := (range_power he j).trans hl
  apply le_trans (Census.union_est _ (fun G a => ValidTicket g a G) (g.lot hh)
    (casesAt (width s) j x) (fun _ h => h) (C:=(cut s^27)^(2^j))
    (fun G h => ticket hs hu hp ht (mem_filter.mp h).2.1))
  apply le_trans _ (pow_le_pow_left₀ (by have := hs.low.1;positivity) hs.tax (2^j))
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by have := hs.low.1;positivity)
  exact_mod_cast cases_bound he x j

theorem caseAt (hh : Fails g a₁ x n) (hd : 100 ≤ (width s)) (hl : 3*n < L)
    (hb : rangeAt (width s) j ≤ n) (ht : n < rangeAt (width s) (j+1)) :
    ∃ G ∈ casesAt (width s) j x, ValidTicket g a₁ G := by
  obtain ⟨y,hy,G,hg,he,hc,hv⟩ := hh.signed hd hl hb
  have hx : Near x y (rangeAt (width s) (j+2)) :=
    (mem_ball.mp hy).mono ((Nat.mul_le_mul_left 24 ht.le).trans (range_jump (width s) (j+1)))
  have hp := range_jump (width s) j
  have hp' : 24*rangeAt (width s) (j+1) ≤ rangeAt (width s) (j+2) := range_jump (width s) (j+1)
  refine ⟨G,mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hx,hg⟩,hc,?_,?_⟩,hv⟩
  · exact fun i hi => (hx.trans (mem_ball.mp (he.1 hi))).mono (by omega)
  exact fun i hi => (hx.trans (mem_ball.mp (he.2 hi))).mono (by omega)

end Dyson.Ramp
