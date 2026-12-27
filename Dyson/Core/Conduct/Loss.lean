module
public import Dyson.Core.Limit.Physical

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

/-- Cost at a root of failing to compensate a displacement by a coboundary. -/
def loss (a : Root M) := M.Fresh fun y => |dx (a,y) + grad value (a,y)|

theorem loss_nn (a : Root M) : 0 ≤ loss a := M.Fresh.ge fun _ => abs_nonneg _

theorem loss_bound (M : Model) : M.pool loss ≤ √(2*Pointed.response M) := by
  let d (e : Step M) := |dx e + grad value e|
  have h : M.flow (fun e => d e ^ 2) ≤
      2*(M.flow (fun e => martingale e ^ 2) + (1-M.z^2)*M.flow (fun e => value (toPt e)^2)) := by
    rw [← Avg.scale,← Avg.add,← Avg.scale]
    apply M.flow.mono
    intro e
    unfold d
    rw [sq_abs]
    have hz := M.hz
    have hx : 0 ≤ M.z*(1-M.z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2.le)
    have hu := mul_nonneg hx (sq_nonneg (value (toPt e)))
    have hv := sq_nonneg (martingale e-(1-M.z)*value (toPt e))
    simp only [martingale,grad] at hv ⊢
    linarith only [hu,hv]
  rw [show M.flow (fun e => value (toPt e)^2) = M.pool (fun a => value a^2) from
    flow_end (fun a => value a^2),← Pointed.K2] at h
  have hg := Real.le_sqrt_of_sq_le ((M.flow.square d).trans h)
  rw [flow_eq] at hg
  exact hg

def height (a : Root M) (u : Point) : ℝ :=
  if (a.shift u).i ∈ a.B then 0 else (u 0:ℝ)+value (a.shift u)

theorem step_height (a : Root M) (u v : Point) (y : M.Tape)
    (he : (a.shift u).D y = v-u) :
    height a v-height a u = dx (a.shift u,y)+grad value (a.shift u,y) := by
  have ht : (a.shift u).arrive y = a.shift v := by
    rw [Root.arrive_eq,he,Root.shift_shift,add_sub_cancel]
  have hm : (a.shift v).i ∈ a.B ↔ (a.shift u).i ∈ a.B := by
    rw [← ht]
    exact Refresh.mem_jump (a.shift u).closed _ _
  simp only [dx,Root.dx_eq,grad,fromPt,toPt,ht,height,hm,he,Pi.sub_apply,Int.cast_sub,
    show (a.shift u).B = a.B from rfl]
  split
  · rename_i hi
    have hj := hm.mpr hi
    have hu : value (a.shift u) = 0 := Refresh.F_zero M.hp M.hz _ hi
    have hv : value (a.shift v) = 0 := Refresh.F_zero M.hp M.hz _ hj
    simp [hu,hv]
  · ring

end Dyson.Core.Conduct
