module
public import Dyson.Link.Distance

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

open Dyson.Growth
open Dyson.Growth (radius factor)

def span (s : ℝ) := ⌈√(1+s)/10000⌉₊+1
instance span_nonzero (s : ℝ) : NeZero (span s) := ⟨Nat.succ_ne_zero _⟩

theorem span_lower (s : ℝ) : √(1+s) ≤ 10000*span s := by
  unfold span;push_cast;linarith [Nat.le_ceil (√(1+s)/10000)]

theorem span_size : Size (1/2) (fun s => (span s:ℝ)) := by
  have he : Size (1/2) (fun s => √(1+s)/10000) := by
    simp only [div_eq_mul_inv]
    exact ((((Size.const 1).weaken (by norm_num : (0:ℝ) ≤ 1)).sum Size.id).root.mul
      (Size.const _)).weaken (by norm_num)
  simp only [span,Nat.cast_add,Nat.cast_one]
  exact (he.ceil (by norm_num)).sum ((Size.const _).weaken (by norm_num))

theorem span_inv : Size (-(1/2)) (fun s => (span s:ℝ)⁻¹) := by
  apply (((Size.const 10000).div (1/2)).weaken (by norm_num : (0:ℝ)-1/2 ≤ -(1/2))).mono
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have := NeZero.pos (span s)
  rw [abs_of_nonneg (by positivity),← sqrt_eq_rpow,inv_eq_one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  exact (sqrt_le_sqrt (by linarith)).trans (span_lower s)

theorem lost : Fast (fun s => Distant.loss (dust s) (gauge s)) := by
  apply (((quick zero_lt_one 12).const 12).sum ((dust_fast.mul (dust_fast 0)).const 6)).congr
  filter_upwards with s;simp [Distant.loss,pow_two]

theorem taxi_small : Tendsto taxicab atTop (𝓝 0) := by
  have he : Size (-(1/2)) taxicab := by
    apply ((lost.const 2 _).sum ?_ : Size (-(1/2)) (fun s =>
      2*Distant.loss (dust s) (gauge s) + Channel.distance (Growth.factor s)*Cuts.slope s))
    apply ((factor_size.distance.div (1/2)).weaken
      (by norm_num : (0:ℝ)-1/2 ≤ -(1/2))).mono
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have hp := Channel.distance_nn (factor_nn s)
    rw [abs_of_nonneg (mul_nonneg hp (Cuts.slope_pos hs.le).le),Cuts.slope,mul_one_div,
      ← sqrt_eq_rpow]
    exact div_le_div_of_nonneg_left hp (by positivity) (sqrt_le_sqrt (by linarith))
  exact he.to_zero (by norm_num)

structure Scale (s : ℝ) : Prop where
  scope : Census.Scope s
  base : Base s
  big : 100 ≤ span s
  upper : 1000*(span s:ℝ) ≤ √(1+s)
  room : 10*span s ≤ Growth.radius s
  low : 100*Growth.radius s ≤ Ramp.width s
  tv : taxicab s ≤ 1/4
  sparse : 2*Growth.factor s ≤ (span s:ℝ)^3

theorem scale : ∀ᶠ s : ℝ in atTop, Scale s := by
  have hr := (((Size.const 100).mul radius_size).bound (by norm_num : (0:ℝ)+1/2 < 1))
  have hp := ((Size.const 2).mul factor_size).mul (span_inv.pow 3)
  filter_upwards [Census.scope,Ramp.base,eventually_ge_atTop (1000000^2:ℝ),
    taxi_small.eventually_le_const (by norm_num : (0:ℝ) < 1/4),hr,
    (hp.to_zero (by norm_num)).eventually_le_const zero_lt_one] with s hs hb ht hu hv hw
  have h1 := hb.pt
  have h2 := span_lower s
  have h3 : 1000000 ≤ √(1+s) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h4 : 1000*(span s:ℝ) ≤ √(1+s) := by
    unfold span;push_cast;linarith [Nat.ceil_lt_add_one (show 0 ≤ √(1+s)/10000 by positivity)]
  refine ⟨hs,hb,?_,h4,?_,?_,hu,?_⟩
  · exact_mod_cast (show (100:ℝ) ≤ span s by linarith)
  · have hh := Nat.le_ceil (4*gauge s*√(1+s))
    exact_mod_cast (show 10*(span s:ℝ) ≤ Growth.radius s by
      unfold Growth.radius;linarith [mul_le_mul_of_nonneg_right hs.high (sqrt_nonneg (1+s))])
  · rw [rpow_one] at hv
    exact_mod_cast (show 100*(Growth.radius s:ℝ) ≤ Ramp.width s by
      unfold Ramp.width;linarith [Nat.le_ceil (65536*s)])
  rw [inv_pow,← div_eq_mul_inv] at hw
  have := NeZero.pos (span s)
  exact (div_le_one (by positivity)).mp hw

end Dyson.Link
