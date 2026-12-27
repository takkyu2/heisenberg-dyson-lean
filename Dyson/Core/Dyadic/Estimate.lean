module
public import Dyson.Core.Dyadic.Pieces

@[expose] public section
noncomputable section
namespace Dyson.Core.Dyadic
open Finset Matrix Function Filter Topology Refresh Real Dyson.Core.Pointed Bridge Network Sweeps Dilute Journey
open HalfPlane Ports Pass Exposure
open Dyson.Core.Geometry hiding extend
open Extension (fourth fourth_nn)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ} [NeZero N]
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
open Shelter (boxAvg extend tally integral)
open Diamagnetic (beam beam_pos beam_sq)
open Shelves (Booked)
variable {u : ℕ}
open Extension (energy_nn budget_nn)
variable {D H : Step M → ℝ}

def rate (s : ℝ) (m : ℕ) :=
  (Journey.cost s (major s 8) + 12 * norm s + 5 * √(√(sumCost s m 4)) +
    Journey.cost s (Extension.budget m 8)) * Extension.constant s m +
    √(Extension.budget m 2)

theorem rate_nn (s : ℝ) (m : ℕ) : 0 ≤ rate s m := by
  have := cost_nn s (major s 8)
  have hu := cost_nn s (Extension.budget m 8)
  have hv := norm_nn s
  have he := Extension.constant_nn s m
  unfold rate;positivity

theorem O5 (hg : Good s M) (hb : Booked s m k M) (hc : Arch.Frozen m)
    (F : Root M → ℝ) (t : Fin 3) :
    |M.flow (fun e => Islands.displacement t e * Extension.cut m k F e.1)| ≤
      rate s m * √(Extension.energy F) + overhead s m F := by
  rw [Islands.decompose]
  apply (abs_add_le ..).trans
  apply le_trans (add_le_add ((abs_add_le ..).trans (add_le_add (space hg hb hc F t)
    (enter_price hb hc F t))) (gauge_energy hb hc F t))
  unfold rate;exact le_of_eq (by ring)

theorem volume_top (H : Pointed.Fine s φ) : Tendsto (fun M => √M.V) φ atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp H.side)

theorem limit_mass (hc : ColdLimit s φ) (m : ℕ) (X : ℝ) :
    Tendsto (fun M => expense s m * √X / √((1-M.z)*M.V)) φ (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Shelves.cold_mass hc))

end Dyson.Core.Dyadic
