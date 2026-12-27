module
public import Dyson.Pause.Initial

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

open Redraw

theorem zero (μ : Mesh L) (n : ℕ) (x : Site L) :
    μ.run n (fun r => gain r x) = 0 := by
  induction n generalizing x with
  | zero => simp [gain,axial,disp]
  | succ n ih =>
    rw [Mesh.front]
    simp only [Grain.gain_cons,Avg.add,Avg.const,ih,add_zero]
    exact Calm.centered μ x (coord 0)

theorem centering (μ : Mesh L) (n : ℕ) (x y : Site L) :
    |μ.run n (fun r => wind μ {x} r y)| ≤ billAt μ n 1 := by
  by_cases hy : y ∈ ({x} : Finset (Site L))
  · simp only [Drag.blocked μ hy,Avg.const,abs_zero]
    have := units_nn L;have := bill_nn μ n;unfold billAt;positivity
  have ht := Redraw.chain μ n {x} (C:=1) zero_le_one
    (F:=fun r => gain r y) (fun r => (hit_bound r y).trans
      (by rw [one_mul];linarith only [hits_nn r,Real.add_one_le_exp (2*hits r)]))
  rw [zero,sub_zero] at ht
  apply le_trans _ ht
  apply le_of_eq;congr 1;apply Truncate.run_eq;intro r hr
  rw [Drag.wind_eq,ite_eq_right hy,hr]

theorem small_bill (L : ℕ) [NeZero L] (s : ℝ) :
    ∀ᶠ g in fine L s, ∀ m ≤ g.n, billAt g.p m 1 ≤ dust s := by
  let K := s/2*(units L*exp (2*Screen.tariff L 2*(s/2)))
  have hv : Tendsto (fun g : Grid L s => billAt g.p g.n 1) (fine L s) (𝓝 0) := by
    have he (g : Grid L s) : billAt g.p g.n 1 = g.p.d*K := by
      unfold K billAt factorAt;rw [g.dur]
      linear_combination g.p.d*units L*exp (2*Screen.tariff L 2*(s/2))*g.dur
    simp only [he];simpa only [zero_mul] using (Grid.vanishes L s).mul_const K
  filter_upwards [hv.eventually_le_const (dust_pos s)] with g hg m hm
  have := units_nn L;have := g.p.hd
  unfold billAt factorAt at *;apply le_trans _ hg
  have hq : 0 ≤ Screen.tariff L 2 := by unfold Screen.tariff;positivity
  gcongr

end Dyson.Pause
