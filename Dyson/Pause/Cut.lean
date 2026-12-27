module
public import Dyson.Pause.Single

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

def clipAt (s : ℝ) := 1+Census.basic s

theorem clip_pos (s : ℝ) : 0 < clipAt s := by unfold clipAt;linarith [basic_nn s]
theorem clip_size : Size 0 clipAt := (Size.const _).sum basic_size

def sideWind (μ : Mesh L) (s : ℝ) (x : Site L) (r : Story L) (y : Site L) :=
  cut (clipAt s) (wind μ {x} r y)

theorem side_le (μ : Mesh L) (s : ℝ) (x : Site L) (r : Story L) (y : Site L) :
    |sideWind μ s x r y| ≤ clipAt s := Truncate.cut_abs (clip_pos _).le _

theorem prior_size (μ : Mesh L) (ht : n*μ.d ≤ s) (x y : Site L) :
    μ.run n (fun r => wind μ {x} r y^2) ≤ 1+Truncate.cost4 s := by
  apply le_trans (b:=μ.run n fun r => 1+10^6*(1+s^4+(jumps x r)^4))
  · apply Mesh.compare;intro r hr
    have ha := (Truncate.single_bound (s:=s) (μ:=μ) (r:=r) (by rwa [duration,hr]) x y).2
    nlinarith only [ha,sq_nonneg (wind μ {x} r y^2 - 1)]
  rw [Avg.add,Avg.const,Avg.scale,Avg.add,Avg.const]
  have := Truncate.free_fourth μ ht x;unfold Truncate.cost4;gcongr

def spinCost (s : ℝ) := dust s + √(Truncate.danger s)*√(1+Truncate.cost4 s)
theorem spin_fast : Fast spinCost := dust_fast.sum (Truncate.danger_fast.root.mul
  ((Size.const _).add Truncate.cost4_size).root)

theorem side_mean (hf : Fine μ s) (ht : n*μ.d ≤ s)
    (hb : Redraw.billAt μ n 1 ≤ dust s) (x y : Site L) :
    |μ.run n (fun r => sideWind μ s x r y)| ≤ spinCost s := by
  have hm := (centering μ n x y).trans hb
  have he : μ.run n (fun r => Ledger.one (clipAt s < |wind μ {x} r y|)) ≤ Truncate.danger s := by
    apply le_trans _ (hf.unsafe ht x);apply Mesh.compare;intro r hr
    by_cases h : Truncate.safe μ s x r
    · have hq : 1 + duration μ r ≤ 2^height s := by
        rw [duration,hr];exact (add_le_add (le_refl _) ht).trans hf.scope.time
      have hd : |wind μ {x} r y| ≤ clipAt s :=
        (Drag.amplitude h hq y).trans (le_add_of_nonneg_left zero_le_one)
      simp [Ledger.one,h,not_lt.mpr hd]
    rw [show Ledger.one (¬ Truncate.safe μ s x r) = 1 by simp [Ledger.one,h]]
    exact one_le _
  have hy := Truncate.truncate _ _ _ he (prior_size μ ht x y)
  have hx := ((μ.run n).difference (fun r => wind μ {x} r y)
    (fun r => sideWind μ s x r y)).trans hy
  rw [abs_sub_comm] at hx
  unfold spinCost;linarith only [hm,hx,abs_sub_abs_le_abs_sub
    (μ.run n (fun r => sideWind μ s x r y)) (μ.run n (fun r => wind μ {x} r y))]

end Dyson.Pause
