module
public import Dyson.Energy.Gains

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

theorem drift_end (μ : Mesh L) (A : Rewards L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    driftNet μ A B (r++[c]) = driftNet μ A B r + net μ (A (travel B r) r.reverse) c := by
  rw [driftNet,Cuts.join];simp [cuts,driftNet]

theorem wind_recorded (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    wind μ (travel B r) (record B r).reverse = wind μ (travel B r) r.reverse := by
  have ht := rear_back μ B (record B r)
  rw [sheet_record,travel_record,rear_back,neg_inj] at ht
  exact ht.symm

theorem signal_recorded (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    signal μ (travel B r) (record B r).reverse = signal μ (travel B r) r.reverse := by
  funext e;simp only [signal,leg,sideCost,wind_recorded]

theorem net_seen (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    net μ (signal μ B r) (seen B c) = net μ (signal μ B r) c := by
  cases c with
  | none => rfl
  | some e =>
    by_cases he : Free B e
    · simp [net,seen,he,strokeAt,signal]
    simp [seen,he]

theorem adapted (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    billNet μ B (record B r) = billNet μ B r := by
  unfold billNet
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton r c ih =>
    rw [record_join,record,record,drift_end,drift_end,ih,travel_record,signal_recorded,net_seen]

theorem fee_record (μ : Mesh L) (x : Site L) (r : Story L) :
    fee μ x (record {x} r) = fee μ x r := adapted ..

end Dyson.Energy
