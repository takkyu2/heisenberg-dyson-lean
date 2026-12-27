module
public import Dyson.Crossing.Spill

@[expose] public section
noncomputable section
namespace Dyson.Crossing
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
open Dyson.Energy (signal leg net strokeAt budget driftNet expense)
open Dyson.Cubic (mode Wave mean mean_sub mean_const mode_zero intCube mode_abs mean_scale)
open Dyson.Collision (spec_nn mean_abs spectral_mono dampStep alpha discount smoothing)
open Dyson.Thermal (heat spectral)
open Dyson.Influx
open Dyson.Information (pick pick_exchange pick_eq Observable Family prior)
open Dyson.Stride (payback Close)
open Dyson.Truncate (Fine cut)
open Dyson.Pause (inner outer layer steps clipAt sideWind localSum both)
open Dyson.Shell (occupied second disks)
attribute [local irreducible] Geometry.ball
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}
variable {K' : ℝ}
variable {ξ : Wave} {f₀ : Family L} {J : ℕ}
variable {m₀ : ℕ} {a₀' : Play L}

def outerFee (C s : ℝ) :=
  Shell.offset C s + Shell.cover s*Census.cost s/s^(3/25:ℝ)

def innerFee (s : ℝ) := population (inner s)*Census.cost s*rate s+
  population (inner s)*(population (outer s)*(8*(2*Census.cost s)^2)*(strength s^2+clipAt s^2))

theorem outer_order (hc : 0 < C) : Size (-(81/50)) (outerFee C) :=
  ((Shell.offset_order hc).weaken (by norm_num : (-4:ℝ) ≤ -(81/50))).sum
    (((Shell.cover_order.mul Census.cost_size).div (3/25)).weaken (by norm_num))

theorem inner_order : Size (-(81/50)) innerFee := by
  have ha := (Pause.pop_order.mul Census.cost_size).mul rate_size
  have hb := (Size.const 8).mul (((Size.const 2).mul Census.cost_size).pow 2)
  have hd := (strength_size.power 2).sum (Pause.clip_size.power 2)
  have he := Pause.pop_order.mul (((population_size (by norm_num) Pause.outer_size).mul hb).mul hd)
  exact (ha.weaken (by norm_num)).sum (he.weaken (by norm_num))

theorem outer_mean (hc : Clean G₁ hh C) (y : Site L) :
    G₁.lot hh (fun a => outside s a.2 y) ≤ outerFee C s := by
  have ht := G₁.time
  have hd := Shell.stack (ν:=G₁.lot hh) (P:=fun a => occupied a.2 y)
    (W₂:=fun _ => 1) (Census.cost_pos ht).le
    (fun R => by simpa using Shell.occupied_est hc.pins y R) (layer s) s
  simp only [one_mul] at hd
  simp only [outside,Avg.add,Avg.const,Avg.scale]
  apply add_le_add
  · unfold Shell.offset
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (Shell.square_nn ..) (by norm_num))
      (by unfold Shell.anomaly;positivity)
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*Shell.size s^2)).trans
  rw [← mul_div_assoc,← mul_assoc (2*Shell.size s^2),← Shell.cover]
  apply div_le_div_of_nonneg_left (mul_nonneg (Shell.cover_nn s) (Census.cost_pos ht).le)
    (by positivity)
  simpa only [Pause.inner,Nat.cast_pow,Nat.cast_ofNat] using Pause.inner_lower s

theorem inner_mean (hc : Clean G₁ hh C) (hs : Ready s) (y : Site L) :
    G₁.lot hh (fun a => nearCost s a.2 y) ≤ innerFee s := by
  simp only [nearCost,Avg.add,Avg.mul]
  apply add_le_add (mul_le_mul_of_nonneg_right (Shell.occupied_est hc.pins y _)
    (rate_nn G₁.time))
  have := population_nn (outer s)
  apply le_trans _ (mul_le_mul_of_nonneg_right (room y (inner s)) (by positivity))
  simp only [debit,Avg.sum,Avg.mul]
  apply (sum_le_card_nsmul _ _ _ _).trans_eq (nsmul_eq_mul ..)
  intro x _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [one_mul] using Shell.second_est (Palm.plain hc hs 0) y x (outer s)

end Dyson.Crossing
