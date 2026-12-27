module
public import Dyson.Link.Gate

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

theorem hit_length (r : Story L) : Screen.hits r ≤ r.length := by
  induction r with
  | nil => simp [Screen.hits]
  | cons c r ih => cases c <;> simp only [Screen.hits,Screen.bill,List.length_cons,Nat.cast_add,
      Nat.cast_one] <;> linarith

theorem joint_step (μ : Mesh L) (ha : a.1 = x ∧ tip a = y ∨ a.1 = y ∧ tip a = x)
    (hi : x ∉ B) (hj : y ∉ B) (hn : x ≠ y) (hx : Quiet x r) (hy : Quiet y r) :
    μ.d*(r.length-Screen.hits r)*(1-6*μ.d)^r.length ≤ course μ B r x y := by
  have he : Gas.swap (some a) x = y := by
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Gas.swap]
  have ht : 0 ≤ 1-6*μ.d := by linarith [μ.hs]
  induction r generalizing B with
  | nil => simp [Screen.hits,Matrix.one_apply,hn]
  | cons c r ih =>
    have ha' : Free B a := by
      rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
    have h1 := hx _ List.mem_cons_self
    have h2 := hy _ List.mem_cons_self
    have h3 : Quiet y r := fun e he => hy e (List.mem_cons_of_mem _ he)
    have h4 := ih (vacant h1 hi) (vacant h2 hj)
      (fun e he => hx e (List.mem_cons_of_mem _ he)) h3
    have hp := pow_nonneg ht r.length
    have hn' : 0 ≤ 1-Screen.bill c := by cases c <;> simp [Screen.bill]
    have hu := mul_le_mul (stay_gate μ B h1) h4
      (mul_nonneg (mul_nonneg μ.nn (sub_nonneg.mpr (hit_length r))) hp) (gate_pos ..)
    have hv := mul_le_mul (step_gate μ c ha' he) (stay μ (send B c) h3) hp (gate_pos ..)
    let G (i : Site L) := gate μ B c x i * course μ (send B c) r i y
    have hg : G x + G y ≤ ∑ i, G i := by
      rw [← sum_pair hn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        mul_nonneg (gate_pos ..) (course_pos ..)
    rw [Flood.front,Matrix.mul_apply]
    apply le_trans _ ((add_le_add hu hv).trans hg)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,Screen.hits,pow_succ]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg μ.d) hn') hp]

theorem stay_half (h : (r.length:ℝ)*μ.d ≤ 1/12) :
    1/2 ≤ (1-6*μ.d)^r.length := by
  have ht := one_add_mul_le_pow (show -2 ≤ -(6*μ.d) by linarith [μ.hs]) r.length
  rw [← sub_eq_add_neg] at ht
  linarith

def Timely (g : Grid L s) (r : Story L) := g.p.d*Screen.hits r ≤ slot s/2

theorem quiet_common (hs : Base s) (hu : Short g) (hr : r.length = g.n+g.n)
    (ht : Timely g r) (ha : Bridge.Adj x y) (hi : x ∉ B) (hj : y ∉ B)
    (hx : Quiet x (r.take (stage g))) (hy : Quiet y (r.take (stage g))) :
    Over (slot s/4) (course g.p B r) x y := by
  let l := r.take (stage g)
  have he : l.length = stage g := by simp [l,hr,min_eq_left hu.count]
  have hn := stay_half (r:=l) (μ:=g.p) (by rw [he];linarith [hs.tiny,hu.upper])
  have hp := slot_pos hs.pt
  have h1 : slot s / 4 ≤ course g.p B l y y :=
    le_trans (by linarith [hs.tiny]) (hn.trans (stay _ _ hy))
  have h2 : slot s / 4 ≤ course g.p B l x y := by
    by_cases hh : x = y
    · rwa [hh]
    obtain ⟨e,he'⟩ := ha.resolve_left hh
    apply le_trans _ (joint_step g.p he' hi hj hh hx hy)
    have hg : Screen.hits l ≤ Screen.hits r := by
      have : Screen.hits r = Screen.hits l + Screen.hits (r.drop (stage g)) := by
        rw [← hits_join,List.take_append_drop]
      linarith [hits_nn (r.drop (stage g))]
    have hw : slot s/2 ≤ g.p.d*(l.length-Screen.hits l) := by
      rw [he];unfold Timely at ht
      linarith [hu.lower,mul_le_mul_of_nonneg_left hg g.p.nn]
    exact le_trans (by ring_nf;exact le_rfl : slot s/4 ≤ slot s/2 * (1/2))
      (mul_le_mul hw hn (by norm_num) (by linarith))
  simpa only [l,List.take_append_drop] using Over.join h2 h1 (by positivity) (r.drop (stage g))

end Dyson.Link
