module
public import Dyson.Scales.Blocks

@[expose] public section
noncomputable section
namespace Dyson.Scales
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
open Dyson.Blur (middle smooth common)
open Dyson.Contact (stream)
open Dyson.Core.Dyadic (scale_pos)
open Dyson.Core.Shelter (boxAvg jump)
open Dyson.Patch (Ordinary budget budget_nn budget_rate)
open Dyson.Census (cost cost_size cost_pos)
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
variable {d₁ d₂ : Fin 3} {M : ℕ} [NeZero M]
variable {A D₁ D₂ J : Spot T → ℝ} {i₂ : Site 2}

def rest (T : World C) (M : ℕ) := 12*slope T*(√(M:ℝ))⁻¹

theorem rest_nn (T : World C) (M : ℕ) : 0 ≤ rest T M :=
  mul_nonneg (mul_nonneg (by norm_num) (slope_nn _)) (by positivity)

theorem scale_eq (M : ℕ) : Dyadic.scale M = M * √(M:ℝ) := by
  rw [Dyadic.scale,show (M:ℝ)^3 = (M:ℝ)^2 * M by ring,
    sqrt_mul (by positivity),sqrt_sq (Nat.cast_nonneg _)]

theorem rest_step (hm : M ≤ T.L) :
    |pairing (2*M) T - pairing M T| ≤ rest T M - rest T (2*M) := by
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  have hk : (√(2:ℝ))⁻¹ ≤ 3/4 := by
    rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
    nlinarith [show 4/3 ≤ √(2:ℝ) by apply le_sqrt_of_sq_le;norm_num]
  apply (twice hm).trans
  rw [scale_eq,rest,rest,Nat.cast_mul,Nat.cast_ofNat,sqrt_mul (by norm_num),mul_inv]
  have hh := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (slope_nn T) (by positivity : 0 ≤ (√(M:ℝ))⁻¹))
  rw [show 3*M*slope T / ((M:ℝ)*√(M:ℝ)) = 3*slope T*(√(M:ℝ))⁻¹ by field_simp]
  linarith only [hh]

def last (T : World C) := 3*topCost T*(T.L:ℝ)⁻¹

theorem top (hm : M ≤ T.L) (hh : T.L ≤ 2*M) :
    |pairing M T| ≤ last T := by
  have he : (T.L:ℝ)*√(T.L:ℝ) ≤ 3*Dyadic.scale M := by
    rw [← scale_eq]
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) (scale_pos M).le,?_⟩
    rw [mul_pow,Dyadic.scale,sq_sqrt (by positivity)]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (T.L:ℝ) ≤ 2*M by exact_mod_cast hh) 3).trans
    rw [mul_pow];exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  apply (block_price hm (field_dual T)).trans
  have hL : (0:ℝ) < T.L := Nat.cast_pos.mpr (NeZero.pos _)
  rw [last,← div_eq_mul_inv,div_le_div_iff₀ (scale_pos _) hL]
  exact (by linarith only [mul_le_mul_of_nonneg_left he (top_nn T)])

theorem chain {M : ℕ} [NeZero M] (hm : M ≤ T.L) : |pairing M T| ≤ rest T M + last T := by
  by_cases hh : 2*M ≤ T.L
  · have he := chain (M:=2*M) hh
    have ht := rest_step hm
    rw [abs_sub_comm] at ht
    apply le_trans _ ((add_le_add ht he).trans_eq
      (show rest T M-rest T (2*M)+(rest T (2*M)+last T) = rest T M+last T by ring))
    simpa only [sub_zero] using abs_sub_le (pairing M T) (pairing (2*M) T) 0
  exact le_add_of_nonneg_of_le (rest_nn ..) (top hm (by omega))
termination_by T.L-M
decreasing_by have := NeZero.pos M;omega

end Dyson.Scales
