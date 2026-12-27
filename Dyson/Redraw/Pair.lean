module
public import Dyson.Redraw.Test
public import Dyson.Stride.Close

@[expose] public section
noncomputable section
namespace Dyson.Redraw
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

open Information Influx

theorem tax_limit (L : ℕ) [NeZero L] (s C : ℝ) :
    Tendsto (fun g : Grid L s => tax g.p g.n s C) (fine L s) (𝓝 0) := by
  let K := C*(Energy.flatFee L s*exp (Screen.tariff L 2*(s/2))) +
    s/2*(units L*(C*inflation L s)*exp (2*Screen.tariff L 2*(s/2)))
  have he (g : Grid L s) : tax g.p g.n s C = g.p.d*K := by
    unfold K tax billAt factorAt
    rw [g.dur]
    linear_combination g.p.d*units L*(C*inflation L s)*exp (2*Screen.tariff L 2*(s/2))*g.dur
  simp only [he]
  simpa only [zero_mul] using (Grid.vanishes L s).mul_const K

theorem identify (g : Grid L s) (hs : 2 ≤ s) (hh : 0 ≤ h) :
    |Stride.paired g h (fee g.p) - money g.p g.n s (exp (-h)) (periods s)| ≤
      tax g.p g.n s (capacity s) := by
  rw [← energy_average]
  let f := reference (L:=L) s (exp (-h)) (periods s)
  change |pick L (fun i => g.p.run g.n (fun r => f i r * fee g.p i r))-
    pick L (fun i => g.p.run g.n (fun r => restEnergy g.p g.n r i * f i r))| ≤ _
  apply (Avg.difference ..).trans
  apply Avg.le;intro i
  simp only [mul_comm (restEnergy ..)]
  exact substitute g.p (by rw [g.dur];linarith) i (reference_test hs (Labels.range hh) _)

theorem available (L : ℕ) [NeZero L] (s : ℝ) :
    ∀ᶠ g in fine L s, ∀ h : ℝ, 0 ≤ h → 2 ≤ s →
      |Stride.paired g h (fee g.p)-money g.p g.n s (exp (-h)) (periods s)| ≤ dust s := by
  filter_upwards [(tax_limit L s (capacity s)).eventually_le_const (dust_pos s)]
    with g hg h hh hs using (identify g hs hh).trans hg

end Dyson.Redraw
