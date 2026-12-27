module
public import Dyson.Pool.Fields

@[expose] public section
noncomputable section
namespace Dyson.Pool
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

theorem charge_size : Size 21 Link.charge := by
  have h₁ : Size 3 (fun s => Geometry.vol (4*width s)) := by
    apply (vol_size (b:=1) (f:=fun s => 4*width s) (by norm_num) ?_).weaken (by norm_num)
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact ((Size.const _).mul width_size).weaken (by norm_num)
  have h₂ : Size 18 (fun s => 4/√(slot s)) := by
    apply (((Size.const 4).div (-18)).weaken (by norm_num : (0:ℝ)-(-18) ≤ 18)).congr
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [slot,sqrt_eq_rpow,← rpow_mul hs.le];norm_num
  exact (h₁.mul (((Size.const 4).weaken (by norm_num : (0:ℝ) ≤ 18)).sum
    h₂)).weaken (by norm_num)

def meter (T : World C) (u : Spot T) :=
  ((2*(20*depthFee T u)+1)^3+2) * (Link.charge T.s *
    ((2*(24*depthFee T u)+1)^3*(1+24*depthFee T u)^6))

theorem stock_meter : Stock (meter (C:=C)) := by
  have h1 := Stock.const (C:=C) zero_le_one
  have h2 := Stock.const (C:=C) (by norm_num : (0:ℝ) ≤ 2)
  have hj := stock_fee (C:=C)
  have hk := hj.scale (by norm_num : (0:ℝ) ≤ 24)
  have hg := Stock.uniform (C:=C) (Poly.of_size charge_size) (fun T => Link.charge_nn T.s)
  exact (((((h2.mul (hj.scale (by norm_num : (0:ℝ) ≤ 20))).add h1).pow 3).add h2).mul
    (hg.mul ((((h2.mul hk).add h1).pow 3).mul ((h1.add hk).pow 6))))

theorem meter_eq (hv : Valid T.g u.1) :
    meter T u = (Geometry.vol (20*zone T.g u.1 u.2)+2) *
      (Link.charge T.s * (Geometry.vol (24*zone T.g u.1 u.2) *
        massAt (24*zone T.g u.1 u.2))) := by
  simp [meter,depthFee,Link.fee,Ledger.one,hv.2.2.2,massAt,Geometry.vol]

theorem area (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, Near x i R → √(f i) ≤ p)
    (hp : 0 ≤ p) : √(around R f x) ≤ Geometry.vol R * p := by
  have he (i) (hi : i ∈ ball x R) : f i ≤ p^2 := by
    have := pow_le_pow_left₀ (sqrt_nonneg _) (hu i hi) 2
    rwa [sq_sqrt (hf _)] at this
  have ht := sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul] at ht
  have hv := Bridge.vol_one R
  rw [sqrt_le_iff,mul_pow]
  exact ⟨mul_nonneg (zero_le_one.trans hv) hp,
    ht.trans (mul_le_mul_of_nonneg_right ((card_ball _ _).trans (by nlinarith))
      (sq_nonneg _))⟩

end Dyson.Pool
