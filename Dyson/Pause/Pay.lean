module
public import Dyson.Pause.Mean

@[expose] public section
noncomputable section
namespace Dyson.Pause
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

def pivotCost (s : ℝ) := upper s (inner s)*(Stride.spent/s^(9/4:ℝ)) +
  2*((slight s (inner s)+upper s (inner s)*(8*length s)*(4/s))*cooling s)

theorem pivot_size : Size (-(33/20)) pivotCost := by
  have hv : Size (-1) (fun s => 4/s) := by simpa using (Size.const 4).div 1
  have h1 := upper_size.mul ((Size.const Stride.spent).div (9/4))
  have h2 := (upper_size.mul ((Size.const 8).mul length_size)).mul hv
  have h3 := (Size.const 2).mul (((slight_fast _).sum h2).mul cooling_size)
  exact (h1.weaken (by norm_num)).sum (h3.weaken (by norm_num))

theorem price {g : Grid L s} (hf : Fine g.p s) (hs : 4 ≤ s) (he : Close g hh)
    (hr : steps g.p s + steps g.p s ≤ g.n)
    (hb : Redraw.billAt g.p (steps g.p s) 1 ≤ dust s) :
    |payback g hh (pivot g.p s (inner s) (steps g.p s))| ≤ pivotCost s := by
  have hm : steps g.p s * g.p.d ≤ s := by
    have ha : steps g.p s ≤ g.n := by omega
    have hx := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha : (steps g.p s:ℝ) ≤ g.n)
      g.p.nn
    linarith [g.dur]
  have hx := observable g.p s (inner s) (steps g.p s)
  have hu := upper_pos s (inner s)
  have hd := short_price (pivot_short _ _ _ _) hu.le hx (pivot_mean hf hm hb _) hr hs hh
  have ha := he.scaled hu hx
  rw [← sub_zero (payback ..)]
  apply le_trans (abs_sub_le _ (2*Stride.paired g h (pivot g.p s (inner s) (steps g.p s))) _)
  rw [sub_zero]
  apply add_le_add ha
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have := Bloch.coldSum_pos;have := g.time
  have ht : 0 ≤ cooling s := by unfold cooling;positivity
  apply hd.trans
  gcongr (_+_ * ?_ * _) * _
  rw [Nat.cast_add]
  linarith [(steps_le g.p (by linarith : 1 ≤ s)).2]

end Dyson.Pause
