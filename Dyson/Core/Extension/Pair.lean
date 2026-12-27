module
public import Dyson.Core.Extension.Bands

@[expose] public section
noncomputable section
namespace Dyson.Core.Extension
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}

def fourth (μ : Avg α) (g : α → ℝ) := √(√(μ (fun a => g a ^ 4)))

theorem fourth_nn (μ : Avg α) (g : α → ℝ) : 0 ≤ fourth μ g := sqrt_nonneg _

theorem fourth_mono (μ : Avg α) {f g : α → ℝ} (h : ∀ a, |f a| ≤ |g a|) :
    fourth μ f ≤ fourth μ g := by
  apply sqrt_le_sqrt;apply sqrt_le_sqrt;apply μ.mono
  intro a
  simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) (h a) 4

theorem limited (μ : Avg α) (f g : α → ℝ) (D : α → Prop)
    (h : μ (fun a => Ledger.one (D a)) ≤ X)
    (hp : μ (fun a => (Ledger.one (D a) * f a)^2) ≤ Y) :
    μ (fun a => Ledger.one (D a) * (|f a| * |g a|)) ≤ √Y * (√(√X)*fourth μ g) := by
  have hg : μ (fun a => (Ledger.one (D a) * |g a|)^2) ≤
      √X * √(μ (fun a => g a^4)) := by
    have ht := schwarz μ (fun a => Ledger.one (D a)) (fun a => g a ^2)
      (X:=X) (by simpa only [Ledger.one,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)] using h)
      (Y:=μ (fun a => g a ^4)) (by simp only [← pow_mul,Nat.reduceMul];exact le_rfl)
    simpa only [mul_pow,sq_abs,Ledger.one,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)] using ht
  have hh := schwarz μ (fun a => |Ledger.one (D a) * f a|) (fun a => Ledger.one (D a)*|g a|)
    (Y:=√X * √(μ (fun a => g a^4))) (X:=Y) (by simpa only [sq_abs] using hp) hg
  rw [Real.sqrt_mul (sqrt_nonneg _)] at hh
  apply le_trans _ hh
  apply μ.mono
  intro a
  unfold Ledger.one;split <;> simp

def fee (m k j : ℕ) (F : Root M → ℝ) (a : Root M) := Ledger.one (Band m k j a)*F a

theorem pair_bound (hb : Booked s m k M) (hc : Arch.Frozen m)
    (h₀ : ∀ a, ¬Well m k a → F a = 0)
    (hf : ∀ j ≤ index M.L, M.pool (fun a => fee m k j F a ^ 2) ≤
      stretch m j ^ (2*q) * X) (G : Root M → ℝ) :
    M.pool (fun a => |F a| * |G a|) ≤ budget m q * √X * fourth M.pool G := by
  let D := range (index M.L+1)
  let J (j : ℕ) (a : Root M) := Ledger.one (Band m k j a) * (|F a| * |G a|)
  have hn (j : ℕ) (a : Root M) : 0 ≤ J j a := mul_nonneg (one_nn _) (by positivity)
  have hh : M.pool (fun a => |F a| * |G a|) ≤ ∑ j ∈ D, M.pool (J j) := by
    rw [← Avg.sum];apply M.pool.mono
    intro a
    by_cases ha : Well m k a
    · obtain ⟨j,hj,hu⟩ := covered ha
      apply le_trans _ (single_le_sum (f:=fun j => J j a) (fun j _ => hn j a) hj)
      simp [J,Ledger.one,hu]
    rw [h₀ a ha,abs_zero,zero_mul]; exact sum_nonneg fun j _ => hn j a
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((billAt_sum m q).sum_le_tsum D fun i _ => billAt_pos _ _ _) (sqrt_nonneg X))
      (fourth_nn M.pool G))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply sum_le_sum
  intro j hj
  have hi := Nat.le_of_lt_succ (mem_range.mp hj)
  apply (limited M.pool F G (Band m k j) (frequency hb hc hi) (hf j hi)).trans
  have hp := zero_le_one.trans (stretch_ge m j)
  rw [mul_comm 2 q,pow_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),billAt]
  exact le_of_eq (by ring)

end Dyson.Core.Extension
