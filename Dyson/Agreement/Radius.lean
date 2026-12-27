module
public import Dyson.Agreement.Paths

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

theorem hermitian (L : ℕ) [NeZero L] : (casimir L).IsHermitian :=
  Core.Angular.C_hermitian (α:=Site L)

theorem radii_eq (L : ℕ) [NeZero L] : radii L = Core.Angular.radiiSq (Site L) := by
  rw [radii,dite_eq_left (hermitian L)]
  rfl

theorem sphere_eq (L : ℕ) [NeZero L] (r : ℝ) :
    sphere L r = Core.Angular.sphere (Site L) r := by
  rw [sphere,dite_eq_left (hermitian L)]
  rfl

theorem radius_eq (L : ℕ) [NeZero L] (s d : ℝ) :
    radiusTail L s d = Core.Layers.radiusTail L s d := by
  simp only [radiusTail,radii_eq,sphere_eq]
  rfl

theorem highest_eq (L : ℕ) [NeZero L] (hs : 0 ≤ s) :
    B L s = Core.Polar.B L s := by
  simp only [B,radii_eq,sphere_eq,norm_eq,← Core.fieldZ_zero hs]
  rfl

end Dyson.Agreement
