module
public import Dyson.Agreement.Paths

@[expose] public section
noncomputable section
namespace Dyson.Agreement
open Finset Filter Topology Heisenberg Matrix MeasureTheory NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {L : ℕ} [NeZero L] {s β t h : ℝ}

theorem P_eq (e : Edge L) : P e = Core.transport 0 (Core.bond e) :=
  Core.pair_bond L e

theorem H_eq (L : ℕ) [NeZero L] (t : ℝ) :
    H L t = Core.hamiltonian Core.bond t 0 := by
  simp only [H,P_eq,Core.hamiltonian,Core.exchange]

theorem Z_eq (L : ℕ) [NeZero L] (t : ℝ) (θ : ℂ) :
    Hz L t θ = Core.hamiltonian Core.bond t (Core.twist L θ) := rfl

theorem Y_eq (L : ℕ) [NeZero L] (t : ℝ) (θ : ℂ) :
    Hy L t θ = Core.yHamiltonian Core.bond t (Core.twist L θ) := by
  simp only [Hy,P_eq];rfl

theorem unbroken (L : ℕ) [NeZero L] (t : ℝ) :
    Hz L t 0 = H L t ∧ Hy L t 0 = H L t := by
  have ht : tensor (fun _ : Site L => 1) = 1 := Core.tensor_one
  constructor
  · rw [Z_eq,H_eq];simp [Core.twist]
  · simp [Hy,phase,ht,H]

theorem exponent_eq (L : ℕ) [NeZero L] (β t h : ℝ) :
    exponent L (β*t) h = (h:ℂ) • Mz L + (-(β:ℂ)) • H L t := by
  rw [H_eq]
  exact Core.torusOp_eq L β t h

theorem transverse_eq (L : ℕ) [NeZero L] (β t c : ℝ) :
    response (Hy L) β t c = Core.Ry L β t c := by
  simp only [response,Y_eq]; rfl

theorem longitudinal_eq (L : ℕ) [NeZero L] (β t c : ℝ) :
    response (Hz L) β t c = Core.Rz L β t c := rfl

end Dyson.Agreement
