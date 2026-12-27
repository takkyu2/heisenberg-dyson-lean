module
public import Dyson.Link.Thin
public import Dyson.Census.Piece
public import Dyson.Grain.Metric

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

open Dyson.Census (Under Scope Clean)
open Dyson.Growth (gauge dust radius factor)
open Dyson.Flat (P shade P_lip shade_nn)
open Dyson.Bloch (reduce ptr)

theorem lift_displacement (h : Near x y R) :
    ∃ v : Cubic.Site, x+reduce L v = y ∧ rad v ≤ 3*(R:ℝ) := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  have he : ptr (v 0,v 1,v 2) = v := by funext i;fin_cases i <;> rfl
  have ht (i) : |(v i:ℝ)| ≤ R := by
    exact_mod_cast (show |v i| ≤ (R:ℤ) by
      have := hv i;simp only [Pi.zero_apply] at this;rw [abs_le];omega)
  refine ⟨(v 0,v 1,v 2),by rw [reduce,he],?_⟩
  simp only [rad];linarith [ht 0,ht 1,ht 2]

theorem tv_P (μ : Mesh L) (n : ℕ) (h : Near x y R) :
    ∑ j, |P μ n x j - P μ n y j| ≤ 3*(R:ℝ)*shade μ n := by
  let F (i : Site L) := ∑ j, |P μ n i j-P μ n y j|
  have he : Grain.Lip F (shade μ n) := by
    intro i v hv
    unfold F
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs ..)
    apply le_trans _ (P_lip μ n i hv)
    exact sum_le_sum fun j _ => (abs_abs_sub_abs_le _ _).trans_eq
      (by rw [sub_sub_sub_cancel_right])
  obtain ⟨v,hv,hu⟩ := lift_displacement h
  have hx := he.global x v
  rw [hv,show F y = 0 by simp [F],zero_sub,abs_neg] at hx
  exact (le_abs_self (F x)).trans (hx.trans (mul_le_mul_of_nonneg_right hu (shade_nn ..)))

def taxicab (s : ℝ) := 2*Distant.loss (dust s) (gauge s) +
  Channel.distance (factor s) * Cuts.slope s

theorem tv (hs : Under μ s r B i) (ht : Land.duration μ r = s)
    (hx : Near i x (15*radius s)) (he : x ∉ B) :
    ∑ j, |course μ B r x j-P μ r.length x j| ≤ taxicab s := by
  have hg : x ∉ Census.patch s i B := fun h => he (mem_inter.mp h).2
  have hu := Channel.variation hs.full.group.reg hg
  rw [ht] at hu
  apply le_trans _ (add_le_add (hs.full.comparison hx he).2 hu)
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_sub_le ..

theorem tv_join (hs : Under μ s r B i) (ht : Land.duration μ r = s)
    (hx : Near i x (15*radius s)) (hy : Near i y (15*radius s))
    (he : x ∉ B) (hf : y ∉ B) (h : Near x y R) :
    ∑ j, |course μ B r x j-course μ B r y j| ≤ 2*taxicab s + 3*(R:ℝ)*shade μ r.length := by
  rw [two_mul]
  apply le_trans _ (add_le_add (add_le_add (tv hs ht hx he) (tv hs ht hy hf)) (tv_P μ _ h))
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum;intro j _
  have h₁ := abs_sub_le (course μ B r x j) (P μ r.length x j) (course μ B r y j)
  have h₂ := abs_sub_le (P μ r.length x j) (P μ r.length y j) (course μ B r y j)
  rw [abs_sub_comm (P μ r.length y j)] at h₂
  linarith

end Dyson.Link
