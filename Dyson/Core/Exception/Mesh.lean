module
public import Dyson.Core.Exception.Change

@[expose] public section
noncomputable section
namespace Dyson.Core.Exception
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Revelation Dilute
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {a : Lift α} {B D : Finset α} {i j : α} {z w p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]
open Dyson.Core.Pointed Refresh FieldLaw
variable {M : Model} {u j : ℕ} {hs : Bracket s u} {φ : Filter Model}

theorem norm_eq (M : Model) (h : ℝ) :
    normAt M h = Switches.avg (fun _ => M.p)
      (fun x : Page M.L M.n => Layer.phase h (Layer.endMap Ledger.day x)) := by
  rw [normAt,Revelation.norm,outcome M.hL M.hp M.n (fun _ _ => 1)]
  simp only [Labels.draw_const,mul_one];rfl

theorem normal (hs : Bracket s u) (j : ℕ) (h y : ℝ) :
    Tendsto (fun n => normAt (grid hs h j n) y) atTop (𝓝 (pinZ (side j) s y ∅)) := by
  have ht : Tendsto (rows j u) atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_mul_of_pos_left (scale u n) (NeZero.pos (OrbitLaw.res j))) (scale_top u)
  refine (((Ledger.planned (side j)).phase_limit s y).comp ht).congr' ?_
  filter_upwards [grid_at hs h j] with n hn
  rw [norm_eq,hn,dt,← rewrite_rows];rfl

theorem shrink_limit (hs : Bracket s u) (j : ℕ) (hh : 0 < h) :
    Tendsto (fun n => shrink (grid hs h j n) u) atTop
      (𝓝 (exp (-(h/2)*(4*smallRate u*(side j:ℝ)^3)) *
        pinZ (side j) s (h/2) ∅ / pinZ (side j) s h ∅)) := by
  simp only [shrink,grid_field hs hh]
  exact ((normal hs j h _).const_mul _).div (normal hs j h _) (Layer.pin_pos hs.pos.le _).ne'

theorem half_limit (hs : Bracket s u) (j : ℕ) (hh : 0 < h) :
    Tendsto (fun n => halfGain (grid hs h j n)) atTop
      (𝓝 (Ry (side j) 1 s (h/2*(side j:ℝ)^3))) := by
  refine (grid_response hs (half_pos hh) j).congr fun n => ?_
  rw [halfGain,Pointed.response,Model.z,grid_field hs (half_pos hh),grid_field hs hh]
  rfl

end Dyson.Core.Exception
