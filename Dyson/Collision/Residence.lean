module
public import Dyson.Collision.Dipole

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

def restAt (d : ℝ) (n : ℕ) (e : Site) :=
  play d n (fun a b => potential (a-b)) 0 e
def chance (d : ℝ) (n : ℕ) (e : Site) := play d n axial 0 e
def sample (d : ℝ) (n : ℕ) (e : Site) (k : Wave) := play d n (meet e k) 0 e

theorem play_congr (d : ℝ) (n : ℕ) {F G : Test} (h : ∀ a b, a ≠ b → F a b = G a b)
    (hab : a ≠ b) : play d n F a b = play d n G a b := by
  induction n generalizing a b with
  | zero => exact h a b hab
  | succ n ih =>
    have he : ∀ i j, i ≠ j → play d n F i j = play d n G i j := fun i j => ih
    have ht := tagStep_congr he hab
    rw [tagStep,tagStep,ih hab] at ht
    rw [nfold,nfold,evolve,evolve,ih hab]
    linear_combination (12*d)*ht

theorem restAt_next (d : ℝ) (n : ℕ) (he : Both e) :
    restAt d (n+1) e = restAt d n e - d * chance d n e := by
  have ha : ∀ a b, a ≠ b → evolve d (fun x y => potential (x-y)) a b =
      potential (a-b) - d * axial a b := by
    intro a b hab;rw [evolve,twoTag_relative a b hab,axial,← potential_equation];ring
  rw [restAt,restAt,chance,next]
  have ht := play_congr (G:=fun a b => potential (a-b) - d * axial a b) d n ha he.nonzero
  rw [ht,play_sub,play_scale]

theorem rest_bounds (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (n : ℕ) :
    0 ≤ restAt d n e ∧ restAt d n e ≤ 1 := by
  constructor
  · rw [restAt,← show play d n (fun _ _ => 0) 0 e = 0 by rw [play_const]]
    exact play_mono hd hs n he.nonzero fun a b h => potential_nonneg _ (sub_ne_zero.mpr h)
  induction n with
  | zero =>
    change potential (0-e) ≤ 1
    rw [he.value];linarith only [Q_twoTag,Q_interval.2]
  | succ n ih =>
    have ht : 0 ≤ chance d n e := by
      have h := play_mono (F:=fun _ _ => 0) (G:=axial) hd hs n he.nonzero
        (fun a b _ => source_nonneg _)
      rwa [play_const] at h
    rw [restAt_next d n he];exact (sub_le_self _ (mul_nonneg hd ht)).trans ih

theorem rest_le (hd : 0 ≤ d) (hs : 24*d ≤ 1) (he : Both e) (hn : 1 ≤ n*d) :
    restAt d n e ≤ 3000/√(n*d) := by
  rw [restAt,relative d n potential he.nonzero]
  exact delay hd hs hn (sub_ne_zero.mpr he.nonzero)

end Dyson.Collision
