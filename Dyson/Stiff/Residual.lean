module
public import Dyson.Stiff.Ordered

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

abbrev Small := Size (-(261/100))

def normalized (s : ℝ) := stiffness s / (2*s)

theorem small_sum {f g : ℝ → ℝ} (hf : Small f) (hg : Small g) :
    Small (fun s => f s + g s) := hf.sum hg

theorem small_scale {f : ℝ → ℝ} (a : ℝ) (hf : Small f) :
    Small (fun s => a*f s) := ((Size.const a).mul hf).weaken (by norm_num)

theorem small_bound {f : ℝ → ℝ} (hf : Small f) :
    ∀ᶠ s in atTop, |f s| ≤ 1/s^(13/5:ℝ) := by
  filter_upwards [hf _ (by norm_num : (-(261/100):ℝ) < -(13/5)),
    eventually_gt_atTop (0:ℝ)] with s hs hp
  rwa [one_div,← rpow_neg hp.le]

theorem gas_small : Small (fun s => normalized s-approx s 1) := by
  have hx : Small (fun s => 1/2*(budget s/s^((1:ℝ)))) :=
    small_scale _ ((budget_size.div 1).weaken (by norm_num))
  apply hx.mono
  filter_upwards [ordered,eventually_gt_atTop (0:ℝ)] with s h hs
  rw [normalized,rpow_one,show stiffness s/(2*s)-approx s 1 =
    (stiffness s-2*s*approx s 1)/(2*s) by field_simp]
  rw [abs_div,abs_of_pos (show 0 < 2*s by positivity)]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*s)).trans_eq; ring

theorem D1_small : Small (fun s => 1/2-m s-returnSum s 1) :=
  (((Size.const Bloch.price1).div (66/25)).weaken (by norm_num : (0:ℝ)-66/25 ≤ -(261/100))).mono
    Bloch.D1

open Dyson.Thermal (zeta phaseVolume bloch lattice spin)
theorem D2_small : Small (fun s => 1/2-m s-(bloch/s^(3/2:ℝ)+Thermal.lattice/s^(5/2:ℝ))) :=
  (((Size.const Bloch.price2).div (66/25)).weaken (by norm_num : (0:ℝ)-66/25 ≤ -(261/100))).mono
    Bloch.D2

theorem bond_small : Small (fun s => bondSum s 1 -
    (zeta (5/2)/(4*phaseVolume))/s^(5/2:ℝ)) := by
  have hx : Small (fun s => 81*zeta 3/s^((3:ℝ))) :=
    ((Size.const _).div 3).weaken (by norm_num)
  apply hx.mono
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  simpa only [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using!
    (Thermal.bond_expansion hs).2

end Dyson.Stiff
