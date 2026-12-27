module
public import Dyson.Energy.Stroke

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

theorem step_one (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    Arc.step (roll [c]) B i = stride B c i := by
  simp [Arc.step,Arc.d,roll,stride,disp,increment,axial]

theorem work_one (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) :
    2*work (sheet μ B [c]) =
      μ.atom (fun e => ∑ i, stride B (repl B c e) i ^ 2) := by
  change 2 * μ.run 1 (fun w => work (raw (roll (Screen.update B [c] w)) B)) = _
  rw [Mesh.front μ 0]
  simp only [Mesh.run_zero,Screen.update,Arc.raw_work,step_one,Avg.div]
  ring

theorem wind_step (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (i : Site L) :
    wind μ B [c] i = μ.atom (fun e => stride B (repl B c e) i) := by
  by_cases hi : i ∈ B <;> simp [stride,Drag.wind_one,hi,Drag.pulse]

theorem work_gain (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    2*work (sheet μ B [c]) - 2*(wind μ B r ⬝ᵥ wind μ B [c]) =
      ∑ a, rate μ B c a * leg μ B r a := by
  have he := Channel.charge μ B c (stroke μ B r)
  simp only [stroke_nil,stroke_some,sub_zero,zero_add] at he
  rw [← he,work_one]
  simp only [stroke_move,sum_sub_distrib,Avg.sub,Avg.sum,Avg.scale,dotProduct,
    wind_step,Finset.mul_sum,mul_assoc]

def deviation (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :=
  2*work (sheet μ B r)-2*duration μ r*(Gas.vol L-B.card)

theorem bill_nil (μ : Mesh L) (B : Finset (Site L)) : deviation μ B [] = 0 := by
  change 2*μ.run 0 (fun w => work (raw (roll (Screen.update B [] w)) B))- _ = _
  simp [Screen.update,Arc.raw_work,Arc.step,Arc.d,idle]

theorem bill_step (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    deviation μ B (r++[c]) - deviation μ B r =
      ∑ a, (rate μ (travel B r) c a - μ.d)*leg μ (travel B r) r.reverse a := by
  rw [deviation,deviation,sheet_join,splice_work,rear_back,neg_dotProduct,duration_join,
    Cuts.duration_tick]
  simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,paid,travel_card,← work_gain]
  unfold wind;ring

end Dyson.Energy
