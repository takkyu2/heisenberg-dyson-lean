module
public import Dyson.Flow.Wind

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
open Dyson.Land (duration duration_nn)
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

def incidence (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (x : Site L) :=
  if x ∈ B then 6*μ.d+strike c x else 0

theorem inc_nn (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (x : Site L) :
    0 ≤ incidence μ B c x := by
  unfold incidence;split
  · exact add_nonneg (mul_nonneg (by norm_num) μ.nn) (strike_nn ..)
  exact le_rfl

def count (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :=
  cuts r fun l c _ => incidence μ (travel B l) c x

theorem count_nn (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    0 ≤ count μ B r x := Cuts.nonneg fun _ _ _ _ => inc_nn ..

theorem count_le (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    count μ B r x ≤ 6*duration μ r+Return.rings r x := by
  unfold duration Return.rings
  rw [mul_left_comm,← Return.constant,← Cuts.add];apply Cuts.mono
  intro l c w _
  unfold incidence;split
  · exact le_rfl
  exact add_nonneg (mul_nonneg (by norm_num) μ.nn) (strike_nn ..)

theorem inc_base (μ : Mesh L) (B : Finset (Site L)) (c : Tick L)
    (h : ∀ x ∈ S, x ∈ B → x ∈ Z) :
    ∑ x ∈ S, incidence μ B c x ≤ Flood.base μ Z c := by
  unfold incidence;rw [← sum_filter]
  have ht : S.filter (· ∈ B) ⊆ Z := fun x hx => h x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  apply (sum_le_sum_of_subset_of_nonneg ht
    (fun _ _ _ => add_nonneg (mul_nonneg (by norm_num) μ.nn) (strike_nn ..))).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Cuts.strike_sum,Flood.base,Information.census_eq]
  linarith only [Rotation.occ_nn c Z]

theorem count_sum (h : Under μ s r B i) (hn : n ≤ radius s) :
    ∑ x ∈ ball i n, count μ B r x ≤ Growth.factor s*(1+s) := by
  apply le_trans _ (h.group.reg.sum.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.dur) (factor_nn _)))
  unfold count Cuts.tally
  rw [← Cuts.sum_over r _ (fun x l c _ => incidence μ (travel B l) c x)]
  apply Cuts.mono;intro l c w he
  exact inc_base _ _ _ fun x hx hb => h.retain he hb ((mem_ball.mp hx).mono (by omega))

end Dyson.Flow
