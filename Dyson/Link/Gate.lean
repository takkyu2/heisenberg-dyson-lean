module
public import Dyson.Link.Share

@[expose] public section
noncomputable section
namespace Dyson.Link
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Core.Network (M)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}
variable {f v E : Site L → ℝ} {z q p : ℝ} {U V : M (Site L)}
variable {A : Site L → Prop} {α : Type}

theorem fixed (hx : strike c x = 0) : Gas.swap c x = x := by
  cases c with
  | none => rfl
  | some a =>
    have he : ¬ (a.1 = x ∨ tip a = x) := fun h =>
      (by rw [strike_some] at hx;linarith [ends_iff a x h] : False)
    exact Equiv.swap_apply_of_ne_of_ne (fun h => he (.inl h.symm)) (fun h => he (.inr h.symm))

theorem vacant (hx : strike c x = 0) (hi : x ∉ B) : x ∉ send B c := by
  intro hh;apply hi;exact (mem_send (c:=c)).mp (by rwa [fixed hx])

theorem stay_gate (μ : Mesh L) (B : Finset (Site L)) (hx : strike c x = 0) :
    1-6*μ.d ≤ gate μ B c x x := by
  rw [gate,Matrix.of_apply,μ.expand]
  have he : Gas.swap (repl B c none) x = x := by
    simp only [repl];split
    · rfl
    exact fixed hx
  have hf (a : Edge L) :
      -(ends a x) ≤ one (Gas.swap (repl B c (some a)) x = x) - 1 := by
    by_cases ha : a.1 = x ∨ tip a = x
    · linarith [ends_iff _ _ ha,one_nn (Gas.swap (repl B c (some a)) x = x)]
    have hz : strike (some a) x = 0 := by simp [strike_some,ends,Ledger.one,not_or.mp ha]
    have hh : Gas.swap (repl B c (some a)) x = x := by
      simp only [repl,Screen.spare];split
      · split
        · exact fixed hz
        rfl
      exact fixed hx
    rw [hh,Ledger.one,ite_eq_left (rfl : x=x),sub_self];exact neg_nonpos.mpr (ends_nn ..)
  rw [he,show one (x=x) = 1 by simp [Ledger.one]]
  have hh := sum_le_sum (s:=univ) (fun a _ => hf a)
  rw [Finset.sum_neg_distrib,sum_ends] at hh
  linarith only [mul_le_mul_of_nonneg_left hh μ.nn]

theorem step_gate (μ : Mesh L) (c : Tick L) (ha : Free B a)
    (he : Gas.swap (some a) x = y) :
    μ.d*(1-bill c) ≤ gate μ B c x y := by
  cases c with
  | some a => simpa only [Screen.bill,sub_self,mul_zero] using gate_pos μ B (some a) x y
  | none =>
    rw [gate,Matrix.of_apply]
    change μ.d*(1-Screen.bill (none : Tick L)) ≤ μ.pull (fun e => one (Gas.swap (repl B none e) x = y))
    simp only [Screen.bill,sub_zero,mul_one,Mesh.pull]
    apply le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr μ.one) (one_nn _))
    apply le_mul_of_one_le_right μ.nn
    apply le_trans _ (single_le_sum (f:=fun e : Edge L =>
      one (Gas.swap (repl B none (some e)) x = y)) (fun _ _ => one_nn _) (mem_univ a))
    simp [repl,seen,Screen.spare,ha,he,Ledger.one]

theorem stay (μ : Mesh L) (B : Finset (Site L)) (hx : Quiet x r) :
    (1-6*μ.d)^r.length ≤ course μ B r x x := by
  have ht : 0 ≤ 1-6*μ.d := by linarith [μ.hs]
  induction r generalizing B with
  | nil => simp
  | cons c r ih =>
    rw [List.length_cons,pow_succ',Flood.front,Matrix.mul_apply]
    apply le_trans _ (single_le_sum (f:=fun i =>
      gate μ B c x i * course μ (send B c) r i x)
      (fun _ _ => mul_nonneg (gate_pos ..) (course_pos ..)) (mem_univ x))
    exact mul_le_mul (stay_gate μ B (hx c List.mem_cons_self))
      (ih _ (fun i hi => hx _ (List.mem_cons_of_mem _ hi))) (pow_nonneg ht _) (gate_pos ..)

end Dyson.Link
