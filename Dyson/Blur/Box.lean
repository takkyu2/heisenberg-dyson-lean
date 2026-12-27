module
public import Dyson.Patch.Total

@[expose] public section
noncomputable section
namespace Dyson.Blur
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
open Dyson.Patch (Ordinary budget center budget_nn chargeFee charge_nn)
open Dyson.Core.Shelter (extend boxAvg)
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

def mean (M : ℕ) [NeZero M] (f : Site L → ℝ) (x : Site L) :=
  (∑ i : Site M, f (x+extend L i))/(M:ℝ)^3

theorem mean_eq (M : ℕ) [NeZero M] (f : Site L → ℝ) (x : Site L) :
    mean M f x = pick M (fun i => f (x+extend L i)) := by
  rw [pick_eq,Gas.vol,Core.volume,Nat.cast_pow];rfl

theorem mean_dual (M : ℕ) [NeZero M] (f v : Site L → ℝ) :
    mean M f ⬝ᵥ v = f ⬝ᵥ boxAvg M v := by
  simp only [dotProduct,mean,boxAvg,mul_div_assoc',div_mul_eq_mul_div,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_div]
  conv => lhs;arg 1;rw [sum_comm]
  conv => rhs;arg 1;rw [sum_comm]
  congr 1;apply sum_congr rfl;intro i _
  have h := Equiv.sum_comp (Equiv.addRight (extend L i)) (fun x => f x * v (x-extend L i))
  simpa only [Equiv.coe_addRight,add_sub_cancel_right] using h

theorem move_near (x : Site L) (i : Site M) : Near x (x+extend L i) M := by
  apply near_iff.mpr;refine ⟨Geometry.point i,?_,rfl⟩
  intro j;have h := (i j).val_lt;simp only [Pi.zero_apply,Geometry.point];omega

theorem move_inj (h : M ≤ L) (x : Site L) :
    Function.Injective (fun i : Site M => x+extend L i) := by
  intro i j he
  have ht := add_left_cancel he
  funext k
  have hh := congrFun ht k
  change Int.cast ((i k).val:ℤ) = (Int.cast ((j k).val:ℤ) : ZMod L) at hh
  push_cast at hh
  have hx := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt ((i k).val_lt.trans_le h),
    ZMod.val_natCast_of_lt ((j k).val_lt.trans_le h)] at hx
  exact ZMod.val_injective _ hx

theorem mean_close (h : ∀ y, Near x y M → |f y-t| ≤ b) : |mean M f x-t| ≤ b := by
  rw [mean_eq,← (pick M).const t,← Avg.sub]
  exact (Avg.abs_le ..).trans (Avg.le _ fun i => h _ (move_near ..))

theorem mean_on (h : M ≤ L) (hx : Near x y R) (hr : R+M ≤ n) (f : Site L → ℝ) (t : ℝ) :
    |mean M f y-t| ≤ (∑ i ∈ ball x n, |f i-t|)/(M:ℝ)^3 := by
  rw [mean_eq,← (pick M).const t,← Avg.sub]
  apply (Avg.abs_le ..).trans
  rw [pick_eq,Gas.vol,Core.volume,Nat.cast_pow,Avg.const]
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (M:ℝ)^3)
  rw [← sum_image (f:=fun i => |f i-t|) (move_inj h y).injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro i hi;obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (hx.trans (move_near y j)).mono hr

end Dyson.Blur
