module
public import Dyson.Incoming.End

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

def work (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (v : Site L → ℝ) :=
  wind μ B [c]+gate μ B c *ᵥ v-v

theorem work_eq (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (v : Site L → ℝ) (x : Site L) :
    work μ B c v x = ∑ e, rate μ B c e * (Shelter.free B x * increment (some e) x +
      (v (Gas.swap (some e) x)-v x)) := by
  have hw : wind μ B [c] x =
      Shelter.free B x * μ.atom (fun y => increment (repl B c y) x) := by
    by_cases he : x ∈ B <;> simp [Drag.wind_one,Drag.pulse,Shelter.free,he]
  rw [work,Pi.sub_apply,Pi.add_apply,hw,mulVec,dotProduct,gate_eval,
    Channel.charge μ B c (fun d => increment d x),
    Channel.charge μ B c (fun d => v (Gas.swap d x))]
  have hz : increment (none : Tick L) x = 0 := by simp [increment,Grain.axial,inc]
  have he : Gas.swap (none : Tick L) x = x := rfl
  simp only [hz,he,zero_add,sub_zero,Finset.mul_sum,mul_add,sum_add_distrib,
    mul_left_comm (Shelter.free B x)]
  ring

def change (B : Finset (Site L)) (f v : Site L → ℝ) (e : Edge L) :=
  (axis e:ℝ)*(f e.1*Shelter.free B e.1 - f (tip e)*Shelter.free B (tip e)) +
    (f (tip e)-f e.1)*(v e.1-v (tip e))

theorem edge_sum (hL : 3 ≤ L) (B : Finset (Site L)) (f v : Site L → ℝ) (e : Edge L) :
    ∑ x, f x * (Shelter.free B x*increment (some e) x + (v (Gas.swap (some e) x)-v x)) =
    change B f v e := by
  have he := endpoints hL e
  have hm : (aim e.2).1 = axis e := by unfold axis;generalize e.2 = d;fin_cases d <;> rfl
  rw [← sum_subset (subset_univ ({e.1,tip e} : Finset (Site L))) (by
    intro x _ hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    simp [Gas.swap,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2,increment,Grain.axial,inc,hx])]
  rw [sum_pair he]
  simp [Gas.swap,increment,Grain.axial,inc,he,he.symm,change,hm]
  ring

theorem aggregate (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (f v : Site L → ℝ) :
    f ⬝ᵥ work μ B c v = ∑ e, rate μ B c e * change B f v e := by
  simp only [dotProduct,work_eq,Finset.mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro e _
  rw [← edge_sum μ.wide,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Dyson.Static
