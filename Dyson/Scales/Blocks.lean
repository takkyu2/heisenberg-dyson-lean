module
public import Dyson.Scales.Walk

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

def current (M : ℕ) [NeZero M] (T : World C) (u : Spot T) := boxAvg M (stream u.1) u.2
def pairing (M : ℕ) [NeZero M] (T : World C) := T.mean (fun u => field T u * current M T u)

theorem block_price (hm : M ≤ T.L) (h : Dual T D₁ p) :
    |T.mean (fun u => D₁ u * current M T u)| ≤ p / Dyadic.scale M := by
  have ht := h _ (genuine hm)
  simp only [sample,Contact.block,mul_left_comm (D₁ _),Avg.scale,abs_mul,
    abs_of_pos (scale_pos M)] at ht
  rw [le_div_iff₀ (scale_pos M),mul_comm];exact ht

theorem shift_back (T : World C) (M : ℕ) [NeZero M] (x : T.Point) :
    T.mean (fun u => field T u*current M T (u.1,u.2-x)) =
    T.mean (fun u => shift x (field T) u*current M T u) := by
  rw [← T.shift (fun u => field T u*current M T (u.1,u.2-x)) x]
  simp only [add_sub_cancel_right,shift]

theorem double (T : World C) (M : ℕ) [NeZero M] :
    pairing (2*M) T - pairing M T =
      (∑ i : Site 2, T.mean (fun u => delta T (jump T.L M i) u * current M T u))/8 := by
  have he (u : Spot T) : current (2*M) T u =
      (∑ i : Site 2, current M T (u.1,u.2-jump T.L M i))/8 := Shelter.double ..
  simp only [pairing,he,mul_div_assoc',Finset.mul_sum,Avg.div,Avg.sum,shift_back]
  simp only [delta,Pi.sub_apply,sub_mul,Avg.sub,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,Core.volume,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem twice (hm : M ≤ T.L) :
    |pairing (2*M) T - pairing M T| ≤ 3*M*slope T/Dyadic.scale M := by
  rw [double,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8),div_le_iff₀ (by norm_num)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => block_price hm (corner T M i)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Core.volume];push_cast;exact le_of_eq (by ring)

end Dyson.Scales
