module
public import Dyson.Stiff.Expansion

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

open Dyson.Core.Limit (K WindingLimit)
open Dyson.Thermal (zeta phaseVolume bloch spin)

theorem scale (β t : ℝ) : K β t/(2*t) = normalized (β*t) := by
  rw [Core.Limit.K,normalized,← div_mul_eq_div_div,show β*(2*t) = 2*(β*t) by ring]

theorem winding_positive : ∀ᶠ s : ℝ in atTop,
    ∀ β t : ℝ, 0 < β → β*t = s → WindingLimit β t ∧ 0 < K β t := by
  filter_upwards [Core.Limit.winding,positive] with s hw hp β t hb he
  refine ⟨hw β t he,?_⟩
  rw [Core.Limit.K,he]
  exact div_pos hp hb

theorem M1 : ∀ᶠ s : ℝ in atTop, ∀ β t : ℝ, β*t = s →
    |K β t/(2*t)-(1-2*returnSum s 1-2*Cubic.Q*bondSum s 1)| ≤ 1/s^(13/5:ℝ) ∧
    |K β t/(2*t)-(2*m s-2*Cubic.Q*bondSum s 1)| ≤ 1/s^(13/5:ℝ) := by
  filter_upwards [small_bound gas_small,small_bound mag_small] with s hg hm β t he
  rw [scale,he]
  exact ⟨hg,hm⟩

theorem M10 : ∀ᶠ s : ℝ in atTop, ∀ β t : ℝ, β*t = s →
    |2-K β t/t-(4*(1/2-m s)+(Cubic.Q*zeta (5/2)/phaseVolume)/s^(5/2:ℝ))| ≤
      1/s^(13/5:ℝ) := by
  filter_upwards [small_bound deficit_small] with s hd β t he
  rw [show K β t/t = 2*(K β t/(2*t)) by ring,scale,he]
  exact hd

theorem coefficient : ∀ᶠ s : ℝ in atTop, ∀ β t : ℝ, β*t = s →
    |K β t/(2*t)-(1-2*bloch/s^(3/2:ℝ)+spin/s^(5/2:ℝ))| ≤ 1/s^(13/5:ℝ) := by
  filter_upwards [small_bound spin_small] with s hd β t he
  rw [scale,he]
  exact hd

end Dyson.Stiff
