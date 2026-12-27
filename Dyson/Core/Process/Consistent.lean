module
public import Dyson.Core.Process.Bins

@[expose] public section
noncomputable section
namespace Dyson.Core.Process
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L j n k m q : ℕ} [NeZero L] [NeZero k] [NeZero q]
variable {s h t : ℝ} {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}

theorem logs_limit (hs : 0 ≤ s) (h : ℝ) (F : Room L k → ℝ) (hq : k ∣ q) :
    Tendsto (fun m : ℕ => meshMean (serial edgeSwap) s h (q*m)
      (fun x => F (endMap (serial edgeSwap) x,logs k x))) atTop (𝓝 (clock s h F)) := by
  obtain ⟨d,rfl⟩ := hq
  have hd : NeZero d := ⟨by
    intro he;exact NeZero.ne (k*d) (by rw [he,mul_zero])⟩
  let f := fun n : ℕ => meshMean (serial edgeSwap) s h n (fun x => F (endMap (serial edgeSwap) x,logs k x))
  change Tendsto (fun m => f (k*d*m)) _ _
  apply (((default_physical L).clock_limit hs h F).comp (scale_top d)).congr
  intro m
  rw [Nat.mul_assoc]
  simp [f,logs_mul]

theorem consistent (hs : 0 ≤ s) (h : ℝ) (F : Room L k → ℝ) (hq : k ∣ q) :
    clock s h (fun u : Room L q => F (u.1,combine k u.2)) = clock s h F := by
  apply tendsto_nhds_unique ((default_physical L).clock_limit hs h _)
  apply (logs_limit hs h F hq).congr
  intro m
  simp_rw [← logs_mul,combine_logs hq (dvd_mul_right q m)]

theorem coarse (hs : 0 ≤ s) (h : ℝ) (F : Scenario L k → ℝ) (hq : k ∣ q) :
    observe s h (fun u : Scenario L q => F (combine k u)) = observe s h F :=
  consistent hs h (fun u => F u.2) hq

theorem lump (hs : 0 ≤ s) (h : ℝ) (w : ι → Point × Fin 3)
    (G : Signals k ι → ℝ) (hq : k ∣ q) :
    expectationAt L s h w (fun u : Signals q ι => G (combine k u)) = expectationAt L s h w G := by
  rw [expectationAt,expectationAt,← coarse hs h (sight w G (0:Site L)) hq]
  congr 1
  funext u
  rw [sight,sight,combine_pull]

end Dyson.Core.Process
