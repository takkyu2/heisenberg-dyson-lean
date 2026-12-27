module
public import Dyson.Pause.Station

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

def shortCost (s : ℝ) :=
  (2*tiny s+Census.basic s/s^(49/100:ℝ))+
  (2*tiny s+influence s/s^(1/2:ℝ))

theorem cost_nn (hs : 0 < s) : 0 ≤ shortCost s := by
  have := basic_nn s;have := influence_nn s;have := tiny_nn s;unfold shortCost;positivity

theorem cost_order : Size (-(49/100)) shortCost := by
  have he := small.const 2
  exact ((he _).sum ((basic_size.div _).weaken (by norm_num))).sum
    ((he _).sum ((influence_size.div _).weaken (by norm_num)))

theorem scales : ∀ᶠ s in atTop, inner s ≤ outer s ∧ inner s ≤ 20*radius s := by
  filter_upwards [Pause.inner_size.bound (show (3:ℝ)/25 < 1/4 by norm_num),scope] with s hs ht
  have he : s^(1/4:ℝ) ≤ (outer s:ℝ) := Nat.le_ceil _
  have hp := (zero_lt_one.trans_le ht.one)
  have hv : s^(1/4:ℝ) ≤ √(1+s) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow hp.le (by linarith : s ≤ 1+s)
      (show (0:ℝ) ≤ 1/4 by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le
        (by linarith) (by norm_num))
  have hu : √(1+s) ≤ (radius s:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    exact le_mul_of_one_le_left (sqrt_nonneg _) (by linarith [ht.high])
  exact ⟨Nat.cast_le.mp (hs.trans he),by have := Nat.cast_le.mp (hs.trans (hv.trans hu));omega⟩

theorem short_est (hs : 1 ≤ s) (μ : Mesh L) :
    Census.tail s (steps μ s*μ.d) + effect s (outer s) ≤ shortCost s := by
  have hp := zero_lt_one.trans_le hs
  have ha := basic_nn s;have hb := influence_nn s
  have hv : s^(1/2:ℝ) ≤ (1+(outer s:ℝ))^2 := by
    rw [show (1:ℝ)/2=1/4*(2:ℕ) by norm_num,rpow_mul_natCast hp.le]
    gcongr
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)
  apply add_le_add (add_le_add (le_refl _) _) (add_le_add (le_refl _) _)
  · exact div_le_div_of_nonneg_left ha (by positivity)
      ((Pause.steps_le μ hs).1.trans (le_add_of_nonneg_left zero_le_one))
  exact div_le_div_of_nonneg_left hb (by positivity) hv

end Dyson.Crossing
