module
public import Dyson.Core.Limit.Identity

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

def K (β t : ℝ) := Pointed.stiffness (β*t) / β
def transverseLimit (β t h : ℝ) := Pointed.free (β*t) h / β

def WindingLimit (β t : ℝ) : Prop :=
  Tendsto (fun j => 3/2 * Dyson.Core.A (side j) β t) atTop (𝓝 (K β t)) ∧
  (∀ h ∈ Set.Ioc (0:ℝ) 1, Tendsto (fun j => Ry (side j) β t (h*(side j:ℝ)^3)) atTop
    (𝓝 (transverseLimit β t h))) ∧
  Tendsto (transverseLimit β t) (𝓝[>] 0) (𝓝 (K β t))

theorem scale_A (L : ℕ) [NeZero L] (β t : ℝ) :
    3/2 * Dyson.Core.A L β t = (3/2 * Dyson.Core.A L 1 (β*t))/β := by
  simp only [Dyson.Core.A,one_mul,div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem scale_Y (L : ℕ) [NeZero L] (β t c : ℝ) (hp : 0 ≤ β*t) :
    Ry L β t c = Ry L 1 (β*t) c / β := by
  rw [Ry_formula _ _ _ hp,Ry_formula _ _ _ (by simpa using hp : 0 ≤ 1 * (β*t))]
  simp only [one_mul,div_eq_mul_inv,_root_.mul_inv_rev];ring

/-- A common value for the zero-field and ordered transverse limits.
The volume at each field runs over every sufficiently large even length. -/
theorem winding :
    ∀ᶠ s : ℝ in atTop, ∀ β t : ℝ, β*t = s → WindingLimit β t := by
  filter_upwards [thermodynamic,eventually_ge_atTop (0:ℝ)] with s he hs
  intro β t h;subst s
  refine ⟨?_,fun h hh => ?_,he.1.2.div_const β⟩
  · simp only [scale_A _ β t];exact he.1.1.div_const β
  simp only [scale_Y _ _ _ _ hs]
  exact (he.2 h hh).div_const β

end Dyson.Core.Limit
