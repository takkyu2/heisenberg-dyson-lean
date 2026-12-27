module
public import Dyson.Static.Expand

@[expose] public section
noncomputable section
namespace Dyson.Static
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
open Dyson.Land (duration duration_nn)
open Dyson.Blur (grad smooth)
open Dyson.Core.Shelter (net free)
open Dyson.Contact (stream tape)
open Dyson.Flow (share share_rate share_nn incidence count latter totalAt)
open Dyson.Core.Ledger (one_nn)
open Dyson.Land (duration)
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
variable {d₁ d₂ : Fin 3} {l₄ : Story T.L} {U : Site L → ℝ} {A : Edge L → ℝ}

def Pays (B : Finset (Site L)) (f v E : Site L → ℝ) :=
  (∀ x, 0 ≤ E x) ∧ ∀ e : Edge L, ∀ x ∈ B, e.1 = x ∨ tip e = x → amount f v e ≤ E x

def defects (B : Finset (Site L)) (f v : Site L → ℝ) (e : Edge L) :=
  if Free B e then 0 else amount f v e

theorem allocate (h : Pays B f v E) (e : Edge L) :
    defects B f v e ≤ ∑ x ∈ B, ends e x*E x := by
  have ht (x) (_ : x ∈ B) := mul_nonneg (ends_nn e x) (h.1 x)
  unfold defects;split
  · exact sum_nonneg ht
  next hn =>
    have he : ∃ x ∈ B, e.1 = x ∨ tip e = x := by
      by_cases hi : e.1 ∈ B
      · exact ⟨_,hi,.inl rfl⟩
      exact ⟨_,not_not.mp (fun hh => hn ⟨hi,hh⟩),.inr rfl⟩
    obtain ⟨x,hx,hy⟩ := he
    exact (h.2 e x hx hy).trans ((le_mul_of_one_le_left (h.1 x)
      (ends_iff e x hy)).trans (single_le_sum ht hx))

theorem baseline (h : Pays B f v E) :
    |∑ e, ((if Free B e then change B f v e else 0)-region f v e)| ≤
    ∑ x ∈ B, 6*E x := by
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ∑ e : Edge L, ∑ x ∈ B, ends e x*E x = ∑ x ∈ B, 6*E x := by
    rw [sum_comm];simp only [← Finset.sum_mul,sum_ends]
  rw [← he];apply sum_le_sum;intro e _
  apply le_trans _ (allocate h e)
  by_cases hf : Free B e
  · simp [defects,hf,(natural hf f v).1]
  simpa only [defects,ite_eq_right hf,zero_sub,abs_neg] using region_le f v e

theorem pay_incidence (μ : Mesh L) (B : Finset (Site L)) (c : Tick L)
    (E : Site L → ℝ) :
    ∑ x, incidence μ B c x*E x =
    μ.d*(∑ x ∈ B, 6*E x) + ∑ x ∈ B, strike c x*E x := by
  simp only [incidence,ite_mul,zero_mul,← sum_filter,
    show univ.filter (· ∈ B) = B by ext;simp,add_mul,sum_add_distrib,Finset.mul_sum,
    mul_assoc,mul_left_comm (6:ℝ)]

theorem tick_error (μ : Mesh L) (c : Tick L) (h : Pays B f v E) :
    |f ⬝ᵥ work μ B c v-current B f c| ≤
    (∑ x, incidence μ B c x*E x) + μ.d*|∑ e, region f v e| := by
  rw [aggregate,pay_incidence]
  by_cases hc : seen B c = none
  · have ht := mul_le_mul_of_nonneg_left (baseline h) μ.nn
    rw [sum_sub_distrib,← abs_of_nonneg μ.nn,← abs_mul,mul_sub,abs_of_nonneg μ.nn] at ht
    rw [current_quiet hc,sub_zero]
    simp only [Flood.rate,hc,ite_true,ite_mul,zero_mul]
    have hs (e : Edge L) : (if Free B e then μ.d * change B f v e else 0) =
        μ.d * (if Free B e then change B f v e else 0) := by split <;> simp
    simp_rw [hs,← Finset.mul_sum _ _ μ.d]
    conv => lhs;arg 1;rw [← sub_zero (μ.d * _)]
    apply (abs_sub_le _ (μ.d * ∑ e, region f v e) 0).trans
    rw [sub_zero,abs_mul,abs_of_nonneg μ.nn]
    exact add_le_add (ht.trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => mul_nonneg (strike_nn ..) (h.1 _)))) le_rfl
  apply le_add_of_le_of_nonneg _ (mul_nonneg μ.nn (abs_nonneg _))
  apply le_add_of_nonneg_of_le
    (mul_nonneg μ.nn (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (h.1 _)))
  cases c with
  | none => exact (hc rfl).elim
  | some e =>
    have hf : ¬ Free B e := fun hh => hc (by simp [seen,hh])
    simp only [Flood.rate,ite_eq_right hc,Ledger.one,Option.some.injEq,ite_mul,one_mul,zero_mul,
      Fintype.sum_ite_eq,current,strike_some]
    exact (algebra B f v e).trans (by simpa [defects,hf] using allocate h e)

end Dyson.Static
