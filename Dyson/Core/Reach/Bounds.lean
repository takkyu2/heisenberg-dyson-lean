module
public import Dyson.Core.Reach.Sum
public import Dyson.Core.Refresh.Truncation

@[expose] public section
noncomputable section
namespace Dyson.Core.Reach
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open Refresh Network Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {i j : Site L} {e : Edge L} {r u : Strip L} {g c : Edge L × Bool}
variable {v : List ι} {a : ι → Edge L} {f d : Bits ι}

def amp (x y : Page L n) := spanM (logbook x) (logbook y)

def right (i : Site L) (x y : Page L n) := ∑ j, amp x y i j
def left (i : Site L) (x y : Page L n) := ∑ j, amp x y j i

theorem nonneg (x y : Page L n) : ∀ i j, 0 ≤ amp x y i j := (span_major _ _).top

theorem right_nn (i : Site L) (x y : Page L n) : 0 ≤ right i x y :=
  sum_nonneg fun _ _ => nonneg _ _ _ _

theorem left_nn (i : Site L) (x y : Page L n) : 0 ≤ left i x y :=
  sum_nonneg fun _ _ => nonneg _ _ _ _

theorem left_bound (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h) (ht : 120*p ≤ 1)
    (n : ℕ) (i : Site L) :
    weigh (n:=n) p h (fun x _ => dice p (left i x)) ≤ exp (120*p*n) := by
  let w (r : Strip L) (_ : Finset (Site L)) := ∑ j, boostAt Set.univ p r j i
  have ht' (x : Page L n) : dice p (left i x) = ∑ j, boostAt Set.univ p (logbook x) j i := by
    rw [show left i x = fun y => ∑ j, spanM (logbook x) (logbook y) j i from rfl,
      dice_sum p (fun j y => spanM (logbook x) (logbook y) j i)]
    simp only [budget]
  simp only [ht']
  rw [← Refresh.assess_eq hL hp n w h]
  obtain ⟨ha,hb⟩ := tape_ok L hp n
  exact (ha.boost_col hp ht Set.univ hb i).limit.assess_le (Labels.range hh) ∅

theorem right_bound (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h) (ht : 120*p ≤ 1)
    (n : ℕ) (i : Site L) :
    weigh (n:=n) p h (fun x _ => dice p (right i x)) ≤ exp (120*p*n) := by
  let w (r : Strip L) (_ : Finset (Site L)) := ∑ j, boostAt Set.univ p r i j
  have ht' (x : Page L n) : dice p (right i x) = ∑ j, boostAt Set.univ p (logbook x) i j := by
    rw [show right i x = fun y => ∑ j, spanM (logbook x) (logbook y) i j from rfl,
      dice_sum p (fun j y => spanM (logbook x) (logbook y) i j)]
    simp only [budget]
  simp only [ht']
  rw [← Refresh.assess_eq hL hp n w h]
  obtain ⟨ha,hb⟩ := tape_ok L hp n
  let a := (many L hp n).trial
  obtain ⟨r,_,_⟩ := exists_ne_zero_of_sum_ne_zero (a.total.trans_ne one_ne_zero)
  have hc (j) := ha.boost hp Set.univ r i j
  simp only [hb] at hc
  exact ((Cost.sum _ _ _ hc).limit.assess_le (Labels.range hh) ∅).trans
    ((traffic_rounds L hp.1 ht n).left i)

end Dyson.Core.Reach
