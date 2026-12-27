module
public import Dyson.Flow.Profile

@[expose] public section
noncomputable section
namespace Dyson.Flow
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp Dyson.Link
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open Dyson.Growth (radius factor Size Fast dust)
open Dyson.Ramp (width)
open Dyson.Link (span charge row)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open Dyson.Pool
open Dyson.Core.Sweeps (steps within steps_le steps_symm steps_triangle)
open Dyson.Speed (boost bound bound_nn)
open Dyson.Cuts (jumps strike_nn)
open Dyson.Core.Islands (bottom bottom_spec bottom_small refuge)
open Dyson.Core.Watch (readAt)
open Dyson.Grain (increment)
open Dyson.Cuts (cuts)
open Dyson.Flood (strike)
open Dyson.Return (backAt back_stock center_bound guard_all)
open Dyson.Census (Shield Under)
open Dyson.Growth (radius_size factor_size factor_nn)
open Dyson.Link (fill ext_post)
open Dyson.Patch (Ordinary budget budget_nn budget_rate)
open Dyson.Census (Piece patch influence influence_nn tiny_nn effect)
open Dyson.Growth (tiny small)
open Dyson.Return (hits stock_hits)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
attribute [local irreducible] Geometry.ball
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {e : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v E : Site L → ℝ} {z : ℝ} {α : Type}
variable {T : World C} {u : Spot T} {X Y Z : World C → ℝ}
variable {F G H : Local C} {P Q : Event C}
variable {u₀ v₀ : Geometry.Point} {D₀ : ℕ} {Z₀ : Finset (Site L)}
variable {a₀ : T.Law} {x₀ y₀ i₀ : T.Point} {l l' : Story T.L}
variable {a₁ : T.Law} {i₁ j₁ x₁ y₁ z₁ : T.Point}
variable {l₁ l₂ l₃ : Story L} {Z : Finset (Site L)}

theorem close_same (h : Near x y 0) : x = y := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  have he : v = 0 := by
    ext j;have := hv j;simp only [Pi.zero_apply] at *;omega
  simp [he]

theorem none_near (h : Piece μ s r B Z i) (hx : Near i x (15*radius s))
    (hn : n ≤ radius s) (ha : ¬∃ y ∈ Z, Near x y n) :
    |wind μ B r x| ≤ 2*tiny s + influence s*profile n Z x := by
  have h0 : Distant.Fenced B ∅ x n := by
    refine ⟨empty_subset _,fun y hy he => (ha ⟨y,?_,he⟩).elim⟩
    have ht := (h.near x hx).2 [] r rfl y (by simpa using hy) (he.mono (by omega))
    simpa using ht
  have h1 : x ∉ B := fun hb => notMem_empty _ (h0.2 x hb (Near.self ..))
  have ht := h.decay hx h1 (empty_subset _) h0
  rw [Shell.wind_empty,Pi.zero_apply,sub_zero] at ht
  apply ht.trans
  rw [effect,div_eq_mul_one_div (influence s)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => cost_nn ..)) (influence_nn _))

theorem ordinate (h : Piece μ s r B Z i) (hx : Near i x (15*radius s))
    (hn : n ≤ radius s) : |wind μ B r x| ≤ 2*tiny s + influence s*profile n Z x := by
  by_cases hb : x ∈ B
  · rw [Drag.blocked μ hb,abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (tiny_nn _))
      (mul_nonneg (influence_nn _) (profile_nn ..))
  induction n with
  | zero =>
    apply none_near h hx hn
    rintro ⟨y,hy,he⟩;exact hb ((close_same he).symm ▸ h.sub hy)
  | succ n ih =>
    by_cases ha : ∃ y ∈ Z, Near x y (n+1)
    · obtain ⟨y,hy,he⟩ := ha
      exact (ih (by omega)).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (profile_step hy he) (influence_nn _)))
    exact none_near h hx hn ha

theorem sum_profile (h : (Z.card:ℝ) ≤ p) (hr : n ≤ R) (i : Site L) :
    ∑ x ∈ ball i n, profile R Z x ≤ 8*(1+(R:ℝ)) + p*(81*R) := by
  rw [show profile R Z = fun x => 1/(1+(R:ℝ))^2 + ∑ y ∈ Z, cost R x y from rfl,
    sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  apply add_le_add
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    apply (card_ball ..).trans
    unfold Geometry.vol
    calc
      _ ≤ (2*(1+(R:ℝ)))^3 := by gcongr;linarith [show (n:ℝ) ≤ R by exact_mod_cast hr]
      _ = _ := by ring
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 81*R))
  rw [← nsmul_eq_mul,← sum_const];exact sum_le_sum fun _ _ => sum_cost ..

end Dyson.Flow
