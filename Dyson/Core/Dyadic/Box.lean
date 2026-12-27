module
public import Dyson.Core.Journey.Expand

@[expose] public section
noncomputable section
namespace Dyson.Core.Dyadic
open Finset Matrix Function Filter Topology Refresh Real Dyson.Core.Pointed Bridge Network Sweeps Dilute Journey
open HalfPlane Ports Pass Exposure
open Dyson.Core.Geometry hiding extend
open Extension (fourth fourth_nn)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ} [NeZero N]
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
open Shelter (boxAvg extend tally integral)
open Diamagnetic (beam beam_pos beam_sq)

def array (t : Fin 3) (i : Site L) (u : Site N) : Edge L := (i-extend L u,t)
def group (t : Fin 3) (i : Site L) (N : ℕ) [NeZero N] := univ.image (array (N:=N) t i)

theorem array_inj (i : Site L) (t : Fin 3) (hn : N ≤ L) : Injective (array (N:=N) t i) := by
  intro x y he
  apply BoxFlux.array_inj i hn
  have hq := congrArg Prod.fst he
  exact Prod.ext hq rfl

def test (t : Fin 3) (i : Site L) (N : ℕ) [NeZero N] (e : Edge L) :=
  if e ∈ group t i N then beam N else 0

theorem budget (t : Fin 3) (i : Site L) (N : ℕ) [NeZero N] (hs : 0 ≤ s) :
    Diamagnetic.budget s (test t i N) ≤ s := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  have hm : |beam N| ≤ 1/2 := by
    have ht : 2 ≤ 2*√((N:ℝ)^3) := by
      linarith [Real.one_le_sqrt.mpr (one_le_pow₀ hn (n:=3))]
    rw [abs_of_pos (beam_pos _),beam]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have he (e : Edge L) :
      cosh (2*test t i N e)-1 = if e ∈ group t i N then cosh (2*beam N)-1 else 0 := by
    by_cases h : e ∈ group t i N <;> simp [test,h]
  rw [Diamagnetic.budget]
  apply mul_le_of_le_one_right hs
  simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hh : (group t i N).card ≤ N^3 := card_image_le.trans_eq (card_univ.trans (volume N))
  apply (mul_le_mul_of_nonneg_left (Diamagnetic.cosh_small hm) (Nat.cast_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_right (show ((group t i N).card:ℝ) ≤ (N:ℝ)^3 by
    exact_mod_cast hh) (by positivity : 0 ≤ 4*(beam N)^2)).trans_eq (beam_sq N)

def read (t : Fin 3) (l : Strip L) (B : Finset (Site L)) (i : Site L) := tally B l (i,t)

theorem average (hn : N ≤ L) (t : Fin 3) (i : Site L) (l : Strip L) (B : Finset (Site L)) :
    integral (test t i N) B l =
    beam N * ((N:ℝ)^3 * boxAvg N (read t l B) i) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [Shelter.line,boxAvg]
  rw [← sum_subset (subset_univ (group t i N)) (f:=fun e => test t i N e*tally B l e)
    (by intro e _ hh; simp [test,hh])]
  have he (e : Edge L) (hh : e ∈ group t i N) :
      test t i N e*tally B l e = beam N*tally B l e := by simp [test,hh]
  rw [sum_congr rfl he,← Finset.mul_sum,group,sum_image (array_inj i t hn).injOn,
    mul_div_cancel₀ _ (by positivity)]
  rfl

end Dyson.Core.Dyadic
