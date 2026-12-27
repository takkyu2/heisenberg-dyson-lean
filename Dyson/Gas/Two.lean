module
public import Dyson.Gas.Radius

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

open Collision (Test evolve entry)
def couple (μ : Mesh L) (x : Site L) (f : Test) (p q : Cubic.Site) :=
  μ.atom fun c => f (p+inc c (x+reduce L p)) (q+inc c (x+reduce L q))

def runTwo (μ : Mesh L) (x : Site L) (n : ℕ) (f : Test) (p q : Cubic.Site) :=
  μ.run n fun r => f (p+disp r (x+reduce L p)) (q+disp r (x+reduce L q))

theorem runTwo_next (μ : Mesh L) (x : Site L) (n : ℕ) (f : Test) :
    runTwo μ x (n+1) f = couple μ x (runTwo μ x n f) := by
  funext p q
  rw [runTwo,μ.front,couple]
  apply congrArg μ.atom.op;funext c
  simp only [runTwo,disp,reduce_add,← add_assoc,to_dest μ.wide]

theorem couple_eq (μ : Mesh L) (x : Site L) (f : Test)
    (hn : reduce L p ≠ reduce L q) (hl : size p q < L) :
    couple μ x f p q = evolve μ.d f p q := by
  rw [couple,μ.pair (show x+reduce L p ≠ x+reduce L q from fun h => hn (add_left_cancel h))
    (fun a b => f (p+a) (q+b))]
  simp only [add_zero,evolve,Cubic.twoTag]
  congr 2
  apply sum_congr rfl;intro v hv
  unfold double
  simp only [add_zero,small_bond x hv hl]
  split
  next h => subst q;rw [add_neg_cancel_right];ring
  rw [sub_eq_add_neg];ring

theorem couple_lands (μ : Mesh L) (x : Site L) (c : Tick L)
    (hn : reduce L p ≠ reduce L q) : reduce L (p+inc c (x+reduce L p)) ≠
      reduce L (q+inc c (x+reduce L q)) := by
  intro h;have ht := congrArg (x+·) h
  simp only [reduce_add,← add_assoc,to_dest μ.wide] at ht
  exact hn (add_left_cancel ((swap c).injective ht))

def meter (l : ℕ) (p q : Cubic.Site) := size p q ^ l

theorem meter_nn (l : ℕ) (p q : Cubic.Site) : 0 ≤ meter l p q :=
  pow_nonneg (zero_le_one.trans (size_pos p q)) _

theorem meter_add (hl : j ≤ 2) (hu : rad u ≤ 1) (hv : rad v ≤ 1) :
    meter j (p+u) (q+v) ≤ 9*meter j p q := by
  have hm : size (p+u) (q+v) ≤ 3*size p q := by
    have := size_pos p q;unfold size at *;linarith [rad_add p u,rad_add q v]
  unfold meter
  apply (pow_le_pow_left₀ (zero_le_one.trans (size_pos _ _)) hm _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hl).trans
    (by norm_num)) (meter_nn _ _ _)

end Dyson.Gas
