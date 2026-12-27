module
public import Dyson.Stiff.Residual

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

open Dyson.Thermal (zeta phaseVolume bloch lattice spin)

theorem mag_small : Small (fun s => normalized s-(2*m s-2*Cubic.Q*bondSum s 1)) := by
  apply (small_sum gas_small (small_scale 2 D1_small)).congr
  filter_upwards with s
  unfold approx
  ring

theorem deficit_small : Small (fun s => 2-2*normalized s-
    (4*(1/2-m s)+(Cubic.Q*zeta (5/2)/phaseVolume)/s^(5/2:ℝ))) := by
  apply (small_sum (small_scale (-2) mag_small) (small_scale (4*Cubic.Q) bond_small)).congr
  filter_upwards with s
  ring

theorem spin_small : Small (fun s => normalized s-
    (1-2*bloch/s^(3/2:ℝ)+spin/s^(5/2:ℝ))) := by
  apply (small_sum (small_scale (-(1/2)) deficit_small) (small_scale (-2) D2_small)).congr
  filter_upwards with s
  unfold Thermal.spin Thermal.lattice
  ring

theorem normalized_limit : Tendsto normalized atTop (𝓝 1) := by
  have hg := spin_small.to_zero (by norm_num)
  have hx := ((Size.const (2*bloch)).div (3/2)).to_zero (by norm_num)
  have hy := ((Size.const spin).div (5/2)).to_zero (by norm_num)
  simpa only [sub_add_cancel,add_zero,sub_zero,zero_add] using hg.add ((hx.const_sub 1).add hy)

theorem positive : ∀ᶠ s : ℝ in atTop, 0 < stiffness s := by
  filter_upwards [normalized_limit.eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)]
    with s hg hs
  change 0 < stiffness s / (2*s) at hg
  simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < 2*s)).mp hg

end Dyson.Stiff
