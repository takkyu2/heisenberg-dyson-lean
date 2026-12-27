module
public import Dyson.Stiff.Balance

@[expose] public section
noncomputable section
namespace Dyson.Stiff
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen
open Dyson.Information (load census census_eq)
open Dyson.Thermal (returnSum bondSum)
open Dyson.Influx (periods)
open Dyson.Growth (Size)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L k : ℕ} [NeZero L] {h s z t β : ℝ} {g : Grid L s}

def approx (s z : ℝ) := 1-2*returnSum s z-2*Cubic.Q*bondSum s z

def budget (s : ℝ) :=
  2*s*(Stride.errorPrice/s^(66/25:ℝ)) +
    4*(s^(-(33/20):ℝ)+s^(-(161/100):ℝ)) +
    4*(scatterPrice/s^(13/8:ℝ)) + 4*s*Cubic.Q*(Influx.tailPrice/s^3)

theorem budget_size : Size (-(161/100)) budget := by
  have ht : Size (-3) (fun s => Influx.tailPrice/s^3) := by
    simpa only [zero_sub,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using
      (Size.const Influx.tailPrice).div 3
  have ha := ((Size.const 2).mul Size.id).mul ((Size.const Stride.errorPrice).div (66/25))
  have hb := (Size.const 4).mul ((Size.rpow (-(33/20))).add (Size.rpow (-(161/100))))
  have hc := (Size.const 4).mul ((Size.const scatterPrice).div (13/8))
  have hd := (((Size.const 4).mul Size.id).mul (Size.const Cubic.Q)).mul ht
  exact (((ha.add hb).add hc).add hd).weaken (by norm_num [max_def])

theorem algebra {v n f p l d b Q u e a w c : ℝ}
    (hs : 0 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) (hq : 0 ≤ Q)
    (hn : |v-2*n| ≤ e) (hf : |f-4*p| ≤ 2*a+2*w)
    (hp : |p+s*Q*d| ≤ u) (hl : |l| ≤ w+a) (hb : |b-d| ≤ c) :
    |(2*s*(1-v)+f-2*z*l) - 2*s*(1-2*n-2*Q*b)| ≤
      2*s*e + 4*(a+w) + 4*u + 4*s*Q*c := by
  have h₁ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*s*Q by positivity)
  have h₃ := (mul_le_of_le_one_left (abs_nonneg l) hz.2).trans hl
  have h₀ := hz.1
  rw [← abs_of_nonneg h₀,← abs_mul] at h₃
  nth_rw 1 [← abs_of_nonneg (show 0 ≤ 2*s by positivity)] at h₁
  rw [← abs_mul] at h₁
  nth_rw 1 [← abs_of_nonneg (show 0 ≤ 4*s*Q by positivity)] at h₂
  rw [← abs_mul] at h₂
  apply abs_le.mpr;constructor <;>
    linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp hf,abs_le.mp hp]

end Dyson.Stiff
