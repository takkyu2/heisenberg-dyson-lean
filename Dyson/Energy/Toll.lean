module
public import Dyson.Energy.Idle
public import Dyson.Energy.Adapt

@[expose] public section
noncomputable section
namespace Dyson.Energy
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

def toll (L : ℕ) [NeZero L] (s h : ℝ) := Census.high L h *
    (flatFee L s*exp (Screen.tariff L 2*s))

theorem toll_vanish (L : ℕ) [NeZero L] (s h : ℝ) :
    Tendsto (fun g : Grid L s => g.p.d*toll L s h) (fine L s) (𝓝 0) := by
  simpa only [zero_mul] using (Grid.vanishes L s).mul_const (toll L s h)

theorem erase_lot (g : Grid L s) (hh : 0 ≤ h) (m : ℕ) :
    g.lot hh (fun a => |erasure g.p a.2 (a.1.take m)|) ≤ g.p.d*toll L s h := by
  have hf := flatFee_nn L g.time.le
  have hd := g.p.hd
  have he (r : Story L) : Screen.density h r ≤ Census.high L h :=
    single_le_sum (f:=Layer.phase h) (fun σ _ => (Layer.phase_pos σ h).le) (mem_univ (dest r))
  have hx : 0 ≤ Census.high L h := zero_le_one.trans ((lower_one h []).trans (he []))
  apply le_trans (b:=g.lot hh (fun a => g.p.d*(flatFee L s*exp (2*hits a.1))))
  · apply play_mono;intro r hr B _
    have ht : duration g.p (r.take m ++ r.drop m) ≤ s := by
      rw [List.take_append_drop,duration,hr,g.length]
    simpa only [List.take_append_drop] using idle_cost g.p B ht
  rw [forget_lot g hh (fun r => g.p.d*(flatFee L s*exp (2*hits r))),Avg.scale,Avg.scale]
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [toll,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hf
  change g.p.run (g.n+g.n) (fun r => Screen.density h r * exp (2*hits r)) /
    total g.p (g.n+g.n) h ≤ _
  rw [div_le_iff₀ (total_pos ..)]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (total_ge ..))
  apply ((g.p.run (g.n+g.n)).mono
    (fun r => mul_le_mul_of_nonneg_right (he r) (exp_pos (2*hits r)).le)).trans
  rw [Avg.scale]
  apply mul_le_mul_of_nonneg_left _ hx
  simpa only [g.length] using run_exp g.p (g.n+g.n) 2

end Dyson.Energy
