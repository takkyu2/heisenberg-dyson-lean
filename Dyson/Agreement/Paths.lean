module
public import Dyson.Statement
public import Dyson.Core

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

def encode (a : Core.Lift (Site L)) : Move L := (a.perm, a.disp)

theorem ordered (j : ℕ) (w : Fin j → Edge L) :
    path j w = encode (Core.path j w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [path,ih]
    rfl

theorem run_eq (ω : History L) : run ω = encode (Core.run Core.bond ω) := ordered ..

theorem mass_eq (s : ℝ) (ω : History L) : mass s ω = Core.mass Core.bond s ω := by
  rw [mass,run_eq]
  rfl

theorem norm_eq (L : ℕ) [NeZero L] (s : ℝ) :
    Heisenberg.norm L s = Core.normalizer (Core.bond (L:=L)) s :=
  tsum_congr fun _ => mass_eq ..

theorem law_eq (s : ℝ) (ω : History L) :
    law s ω = Core.law Core.bond s ω := by rw [law,mass_eq,norm_eq];rfl

theorem long_eq (ω : History L) (r : ℕ) : long ω r = Core.longMass r (Core.run Core.bond ω) := by
  unfold long
  rw [run_eq]
  rfl

theorem winding_eq (L : ℕ) [NeZero L] (β t : ℝ) :
    A L β t = Core.A L β t := by
  rw [A,Core.A]
  congr 1
  apply tsum_congr
  intro ω
  rw [law_eq,run_eq]
  rfl

end Dyson.Agreement
