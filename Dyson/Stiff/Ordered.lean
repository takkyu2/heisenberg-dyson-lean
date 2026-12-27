module
public import Dyson.Stiff.Mesh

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

theorem volume :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1/2 →
      |Pointed.free s h-2*s*approx s (exp (-h))| ≤ budget s := by
  filter_upwards [mesh,Core.Limit.thermodynamic,eventually_gt_atTop (0:ℝ)]
    with s hg hd hs h hh ht
  apply le_of_tendsto_of_tendsto ((hd.2 h ⟨hh,by linarith⟩).sub_const _).abs (remainder_limit s)
  filter_upwards [hg h hh ht] with k hk
  have hL : 3 ≤ side k := le_trans (by decide : 3 ≤ 4) (side_ge k)
  let _ := Grid.available hL hs
  have hv : Gas.vol (side k) = (side k:ℝ)^3 := by simp [Gas.vol]
  simpa only [hv] using! le_of_tendsto_of_tendsto
    ((Grid.M2 (side k) hs.le hh).sub_const _).abs (mesh_limit (side k) s) hk

theorem ordered :
    ∀ᶠ s : ℝ in atTop, |stiffness s-2*s*approx s 1| ≤ budget s := by
  filter_upwards [volume,Core.Limit.thermodynamic,eventually_ge_atTop (1:ℝ)]
    with s hv he hs
  have hx := ((Thermal.return_zero_field hs).const_mul 2).const_sub 1
  have hy := hx.sub ((Thermal.bond_zero_field hs).const_mul (2*Cubic.Q))
  apply le_of_tendsto (he.1.2.sub (hy.const_mul (2*s))).abs
  filter_upwards [self_mem_nhdsWithin,Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with h hh ht using hv h hh ht

end Dyson.Stiff
