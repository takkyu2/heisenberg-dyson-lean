module
public import Dyson.Core.Limit.Fare

@[expose] public section
noncomputable section
namespace Dyson.Core.Limit
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
open Islands (free gauge paid current displacement slack)
open Journey (onHop signal entry price project Slope major)
open Extension (fourth)
open Tie (smooth remainder)
open Smooth (inc)

open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}
variable {Hc : ColdLimit s φ}

def arriving (m k : ℕ) (M : Model) :=
  M.flow fun e => dx e * Extension.cut m k value (toPt e)

theorem arriving_eq (m k : ℕ) :
    arriving m k = fun M => flux (smooth m k) M + fare m k (fun _ => Islands.current m k 0) M +
      M.flow (fun e => gauge m k 0 (toPt e)*grad (slack m k value) e) +
      driftGrad m k (fun _ => dx) M := by
  funext M
  have he := Islands.decompose m k 0 (M:=M) value
  simp only [Islands.displacement_zero,mul_comm (Islands.current m k 0 _) _] at he
  unfold arriving flux smooth fare driftGrad
  rw [← he,← Avg.add]
  apply congrArg M.flow.op;funext e
  unfold grad fromPt;ring

theorem arriving_silent (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {δ : Contrast (together hs)} (hδ : Vanish δ) :
    δ (arriving m k) = 0 := by
  have hb : ∀ᶠ M in together hs, M.flow (fun e => dx e ^ 4) ≤ rate s := by
    filter_upwards [(joint hs H).time] with M h;rw [← h];exact dx_fourth M
  rw [arriving_eq,δ.add,δ.add,δ.add,spatial hs hc hw H hδ,current_silent hs hc hw H hδ,
    slack_zero hs hc hw H hδ,tested_cut hs hc hw H hδ (dx_mark _) hb]
  ring

end Dyson.Core.Limit
