module
public import Dyson.Core.Conduct.Offset

@[expose] public section
noncomputable section
namespace Dyson.Core.Conduct
open Finset Matrix Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Enclosure (Link Graph network edge Spans origin neighbor)
open Extension (Band arrow stop cut diff fourth)
open Tie (smooth)
open Shelves (Well Width Booked)
open Dilute (Bracket)
open Probe (ahead prob)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {m k j N : ℕ} {s τ C ε : ℝ}
variable {M : Model} {a : Root M} {u v w : Point} {G : Graph}
variable {F D : Root M → ℝ}

theorem slope (hb : Booked s m k M) (hc : Arch.Frozen m)
    (hu : Journey.Slope (smooth m k M) C) :
    Journey.Slope (M:=M) (corrected m k) (C+2*Extension.budget m 1) := by
  have ht := Extension.budget_nn m 1
  refine ⟨add_nonneg hu.1 (by positivity),?_⟩
  intro v hv D
  have hx : M.pool (fun a => |offset m k (a.shift v)| * |D a|) ≤
      Extension.budget m 1 * fourth M.pool D := by
    rw [Journey.pool_back (fun a => |offset m k a|) (fun a => |D a|) v]
    simpa only [Journey.fourth_shift] using offset_bound hb hc (fun a => D (a.shift (-v)))
  refine le_trans ?_ ((add_le_add (hu.2 v hv D) (add_le_add hx (offset_bound hb hc D))).trans_eq
    (by ring))
  rw [← Avg.add,← Avg.add]
  apply M.pool.mono
  intro a
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [diff,corrected,corrected,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add le_rfl (abs_sub ..))

def cap (m : ℕ) (s : ℝ) :=
  Extension.constant s m * √(TraceLimit.fund s)+2*Extension.budget m 1

theorem late (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) :
    ∀ᶠ M in together hs, Journey.Slope (M:=M) (corrected m k) (cap m s) := by
  filter_upwards [Shelves.booked hs hc hw H,Tie.slope hs hc hw H] with M hb hu
  exact slope hb hc hu

end Dyson.Core.Conduct
