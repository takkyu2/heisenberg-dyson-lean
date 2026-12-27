module
public import Dyson.Static.Pay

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

def first (T : World C) (a : T.Law) (x : T.Point) :=
  priceAt T (a,x)*(span T.s:ℝ)⁻¹

theorem covers_smooth (T : World C) (a : T.Law) :
    Covers T.mesh a.2 a.1 (smooth T a) (first T a) := by
  intro l c w he
  refine ⟨fun _ => mul_nonneg (price_nn ..) (by positivity),?_⟩
  intro e x _ hd
  have hn : Near x e.1 1 ∧ Near x (tip e) 1 := by
    have ha := Bloch.near_tip e
    rcases hd with rfl|rfl
    · exact ⟨Near.self ..,ha⟩
    exact ⟨ha.symm,Near.self ..⟩
  have hh (y) (hy : Near x y 1) :
      |wind T.mesh (send (travel a.2 l) c) w y| ≤ ceilingAt T (a,x) := by
    have ht := moves (a:=a) (l:=l++[c]) (l':=w) (by simpa using he) hy
    rwa [travel_join,travel_front,travel_nil] at ht
  obtain ⟨t,ht⟩ := some_range T a x
  have hg : |smooth T a (tip e)-smooth T a e.1| ≤ 2*levelAt T (a,x)/span T.s :=
    ht.second (hn.1.mono (by have := T.control.scope.large;omega)) e.2
  apply (mul_le_mul hg (add_le_add
    (add_le_add (le_refl (1:ℝ)) (hh _ hn.1)) (hh _ hn.2)) (by positivity)
    (div_nonneg (mul_nonneg (by norm_num) (level_nn ..)) (Nat.cast_nonneg _))).trans
  rw [div_eq_mul_inv,first,priceAt]
  have hp := mul_nonneg (level_nn T (a,x)) (by positivity : 0 ≤ (span T.s:ℝ)⁻¹)
  linarith only [hp]

theorem lap_price (T : World C) (a : T.Law) (x : T.Point) :
    |lap (smooth T a) x| ≤ priceAt T (a,x)*((span T.s:ℝ)⁻¹)^2 := by
  obtain ⟨t,ht⟩ := some_range T a x
  have hh (d : Fin 3) : Near x (x-unitStep T.L d) 1 := by
    simpa using (Blur.east (x-unitStep T.L d) d).symm
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun d _ => ht.two ((hh d).mono
    (by have := T.control.scope.large;omega)) d d).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,div_eq_mul_inv,priceAt]
  push_cast
  have hp := mul_nonneg (level_nn T (a,x)) (sq_nonneg ((span T.s:ℝ)⁻¹))
  linarith only [hp,mul_nonneg (ceiling_nn T (a,x)) hp]

end Dyson.Static
