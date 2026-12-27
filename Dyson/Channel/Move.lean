module
public import Dyson.Channel.Local

@[expose] public section
noncomputable section
namespace Dyson.Channel
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}

def UnitForm (α : Cubic.Site →+ ℝ) := ∀ v ∈ dirs, |α v| ≤ 1

theorem charge (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (F : Tick L → ℝ) :
    μ.atom (fun e => F (repl B c e)) =
    F none + ∑ a : Edge L, rate μ B c a * (F (some a)-F none) := by
  by_cases he : seen B c = none
  · simp only [repl,rate,he,ite_true,Mesh.expand,spare,Finset.mul_sum]
    congr 1;apply sum_congr rfl;intro a _
    by_cases ha : Free B a <;> simp [ha]
  simp only [repl,rate,ite_eq_right he,Avg.const]
  cases c <;> simp [Ledger.one,ite_mul]

theorem source_dom (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L)
    {F : Tick L → ℝ} (hz : F none = 0) (hf : ∀ a, |F (some a)| ≤ ends a i) :
    |μ.atom (fun e => F (repl B c e)) - μ.atom F| ≤ source μ B c i := by
  rw [charge,Mesh.expand,hz,zero_add,zero_add,Finset.mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  unfold source;apply sum_le_sum;intro a _
  rw [sub_zero,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)

theorem UnitForm.steps (h : UnitForm α) (hL : 3 ≤ L) (c : Tick L) (i : Site L) :
    |α (inc c i)| ≤ 1 := by
  cases c with
  | none => simp [inc_none]
  | some a =>
    rcases inc_cases hL a i with he|he
    · simp [he]
    exact h _ he

theorem UnitForm.average (h : UnitForm α) (μ : Mesh L) (B : Finset (Site L)) (c : Tick L)
    (i : Site L) : |μ.atom (fun e => α (inc (repl B c e) i))| ≤ source μ B c i := by
  have hf (a : Edge L) : |α (inc (some a) i)| ≤ ends a i := by
    by_cases he : a.1 = i ∨ tip a = i
    · exact (h.steps μ.wide _ _).trans (ends_iff a i he)
    have hi : inc (some a) i = 0 := (inc_zero μ.wide ..).mpr
      (Equiv.swap_apply_of_ne_of_ne (Ne.symm (not_or.mp he).1) (Ne.symm (not_or.mp he).2))
    rw [hi,map_zero,abs_zero];exact ends_nn ..
  have ht := source_dom μ B c i (F:=fun e => α (inc e i)) (by simp [inc_none]) hf
  rw [μ.jump i α,Cubic.sum_dirs] at ht
  simpa using ht

theorem mean_strike (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    μ.atom (fun e => strike (repl B c e) i) ≤ 6*μ.d + source μ B c i := by
  have ht := source_dom μ B c i (F:=fun e => strike e i) (strike_none _)
    (fun a => by rw [strike_some,abs_of_nonneg (ends_nn ..)])
  rw [μ.expand (fun e => strike e i)] at ht
  simp only [strike_none,strike_some,sub_zero,sum_ends,zero_add] at ht
  linarith only [(abs_le.mp ht).2]

theorem idle_if (c : Tick L) (i : Site L) : inc c i = 0 ∨ 1 ≤ strike c i := by
  cases c with
  | none => exact .inl rfl
  | some a =>
    by_cases he : a.1 = i ∨ tip a = i
    · right;rw [strike_some];exact ends_iff _ _ he
    left;simp [inc,Ne.symm (not_or.mp he).1,Ne.symm (not_or.mp he).2]

end Dyson.Channel
