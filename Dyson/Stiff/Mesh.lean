module
public import Dyson.Stiff.Budget
public import Dyson.Core.Limit.Physical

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

theorem mesh :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1/2 →
    ∀ᶠ k in atTop, ∀ᶠ g in fine (side k) s,
      |g.answer hh.le-2*s*approx s (exp (-h))| ≤
        budget s + 4*periods s*Gas.bill g.p s := by
  filter_upwards [Stride.rate_cost,Crossing.fullEst,Lag.M4,eventually_ge_atTop (256:ℝ)]
    with s hn hf hl hs h hh ht
  have hz := Set.Ico_subset_Icc_self (Lag.exp_mem hh)
  have hb := (Influx.tails (by linarith : 1 ≤ s) hz).2
  filter_upwards [hn h hh,hf h hh,hl h hh ht] with k hg hv hw
  filter_upwards [hg,hv,hw] with g he ha hy
  have hp := money_error g.p hs hz g.dur (periods s)
  rw [balance]
  apply (algebra (by linarith : 0 ≤ s) hz Thermal.Q_pos.le (he hh.le) ha hp hy hb).trans_eq
  unfold budget
  ring

def remainder (L : ℕ) (s : ℝ) := budget s + 4*periods s*(s/2*Gas.border L (s/2))

theorem mesh_limit (L : ℕ) [NeZero L] (s : ℝ) :
    Tendsto (fun g : Grid L s => budget s + 4*periods s*Gas.bill g.p s)
      (fine L s) (𝓝 (remainder L s)) := by
  have hx := Grid.vanishes L s
  have hy := (hx.const_mul (24*(s/2)*(144*(s/2)+12))).add
    (((hx.const_mul (24*Gas.vol L)).const_add (Gas.border L (s/2))).const_mul (s/2))
  simpa only [Gas.bill,Collision.dust,meshError,remainder,mul_zero,add_zero,zero_add]
    using (hy.const_mul ((4:ℝ)*periods s)).const_add (budget s)

theorem remainder_limit (s : ℝ) :
    Tendsto (fun k => remainder (side k) s) atTop (𝓝 (budget s)) := by
  have hx := tendsto_inv_atTop_zero.comp side_limit
  have hy := (hx.const_mul (128*exp (120*(s/2)))).const_mul (s/2)
  simpa only [remainder,Gas.border,div_eq_mul_inv,Function.comp_def,mul_zero,add_zero]
    using (hy.const_mul ((4:ℝ)*periods s)).const_add (budget s)

end Dyson.Stiff
