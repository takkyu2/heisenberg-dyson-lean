module
public import Dyson.Energy.Signal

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

abbrev Rewards (L : ℕ) := Finset (Site L) → Story L → Edge L → ℝ

def driftNet (μ : Mesh L) (A : Rewards L) (B : Finset (Site L)) (r : Story L) :=
  cuts r (fun u c _ => net μ (A (travel B u) u.reverse) c)

def billNet (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :=
  driftNet μ (signal μ) B r

def erasure (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :=
  cuts r (fun u c _ => idleLoss μ (travel B u) u.reverse c)

theorem bill_eq (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    deviation μ B r = billNet μ B r - erasure μ B r := by
  have he := Cuts.telescope r (fun u _ => deviation μ B u)
  simp only [bill_step,rate_change,Cuts.sub,bill_nil,sub_zero] at he
  exact he.symm

theorem single_sum (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    net μ (signal μ (travel B r) r.reverse) c =
    net μ (Shell.residual μ (travel B r) r.reverse) c +
    ∑ i ∈ B, net μ (signal μ (travel {i} r) r.reverse) c := by
  have ht : signal μ (travel B r) r.reverse =
      fun e => Shell.residual μ (travel B r) r.reverse e +
        ∑ i ∈ travel B r, signal μ {i} r.reverse e := funext (signal_rest μ _ _)
  rw [ht,net_add,net_sum μ _ (fun i => signal μ {i} r.reverse),travel,
    sum_image (dest r).injective.injOn]
  simp [travel]

theorem split (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    billNet μ B r = driftNet μ (Shell.residual μ) B r +
      ∑ i ∈ B, billNet μ {i} r := by
  simp only [billNet,driftNet]
  rw [← Cuts.sum_over r B (fun i u c _ => net μ (signal μ (travel {i} u) u.reverse) c),
    ← Cuts.add]
  exact Cuts.congr fun _ _ _ _ => single_sum ..

def fee (μ : Mesh L) (x : Site L) (r : Story L) := billNet μ {x} r

theorem balance (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    deviation μ B r = (∑ i ∈ B, fee μ i r) + driftNet μ (Shell.residual μ) B r -
      erasure μ B r := by rw [bill_eq,split,add_comm];rfl

end Dyson.Energy
