module
public import Dyson.Core.Journey.Tally

@[expose] public section
noncomputable section
namespace Dyson.Core.Journey
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Network Sweeps Layer
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}
variable {B : Finset (Site L)} {i : Site L} {e : Edge L} {g : Edge L × Bool}
variable {l u : Strip L} {x y : Page L n} {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {V : Point → ℝ}
open Shelter (net free tally integral)
variable {f : Site L → ℝ}

theorem refill_net (B : Finset (Site L)) (g : Edge L × Bool) (c : Bool) :
    Shelter.net B (refill B g c) = Shelter.net B g := by
  by_cases hd : Disjoint B {g.1.1,tip g.1}
  · obtain ⟨hx,hy⟩ := (Sweeps.disj _ _).mp hd
    simp [refill,Shelter.net,Shelter.free,hx,hy]
  simp [refill,hd]

theorem refill_integral (B : Finset (Site L)) (l u : Strip L) (f : Edge L → ℝ) :
    integral f B (renew B l u) = integral f B l := by
  induction l generalizing u B with
  | nil => rfl
  | cons g l ih =>
    cases u with
    | nil => rfl
    | cons c u => rw [renew,integral,integral,advance_refill,refill_net,ih];rfl

def count (t : Fin 3) (a : Root M) := tally a.B (logbook a.x) (a.i,t)

def strip (e : Step M) := renew e.1.B (logbook e.1.x) (logbook e.2)

def measure (t : Fin 3) (F : Root M → ℝ) (e : Step M) :=
  Islands.free e.1 * line t (fun v => F (e.1.shift v)) 0 (strip e) e.1.i

theorem flux (t : Fin 3) (F : Root M → ℝ) :
    M.flow (measure t F) = M.pool (fun a => count t a * F a) := by
  have he (y : M.Tape) (a : Root M) : ∑ i, measure t F (Extension.place a i,y) =
      ∑ i, count t (Extension.place a i)*F (Extension.place a i) := by
    let f := Extension.site F a
    change (∑ i, Shelter.free a.B i * line t (sample i f) 0
      (renew a.B (logbook a.x) (logbook y)) i) = ∑ i, tally a.B (logbook a.x) (i,t)*f i
    rw [line_net M.hL,refill_integral,Shelter.line,Fintype.sum_prod_type]
    simp [spatial,ite_mul,mul_comm]
  have hx (y : M.Tape) : M.pool (fun a => measure t F (a,y)) =
      M.pool (fun a => count t a*F a) := by
    exact le_antisymm (Extension.pool_compare fun a => (he y a).le)
      (Extension.pool_compare fun a => (he y a).ge)
  rw [flow_swap]
  simp only [hx,Avg.const]

end Dyson.Core.Journey
