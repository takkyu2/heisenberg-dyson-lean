module
public import Dyson.Core.Traverse.Mean

@[expose] public section
noncomputable section
namespace Dyson.Core.Traverse
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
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

theorem energy_eq (F : Root M → ℝ) :
    energy F = 2*sqPool F - 2*M.flow (fun e => F (toPt e)*F e.1) := by
  have he (e : Step M) : grad F e ^2 = F (toPt e)^2 + F e.1^2 - 2*(F (toPt e)*F e.1) := by
    unfold grad fromPt;ring
  have ht : M.flow (fun e => F (toPt e)^2) = sqPool F := flow_end (fun a => F a^2)
  simp only [energy,he,Avg.sub,Avg.add,ht,flow_start (fun a => F a^2),two_mul]
  rfl

theorem forecast (D : Step M → ℝ) (n : ℕ) (F : Root M → ℝ) :
    M.pool (fun a => meanAt D (n+1) a * F a) =
    M.flow (fun e => D e * F e.1) + M.flow (fun e => meanAt D n (toPt e)*F e.1) := by
  simp only [flow_eq,meanAt_succ,mul_comm _ (F _),Avg.scale,mul_add,Avg.add]
  rfl

theorem evolution (D : Step M → ℝ) (n : ℕ) :
    sqPool (meanAt D (n+1)) - sqPool (meanAt D n) + energy (meanAt D n) =
      sqPool (inc D n) + 2*M.flow (fun e => D e * meanAt D n e.1) := by
  have hh : sqPool (inc D n) = sqPool (meanAt D (n+1)) + sqPool (meanAt D n) -
      2*M.pool (fun a => meanAt D (n+1) a*meanAt D n a) := by
    unfold sqPool inc
    rw [← Avg.scale,← Avg.add,← Avg.sub]
    congr 1;funext;ring
  rw [hh,forecast,energy_eq]
  ring

def score (D : Step M → ℝ) (n : ℕ) := meanSq D n + sqPool (meanAt D n)

theorem score_zero (D : Step M → ℝ) : score D 0 = 0 := by
  simp [score,sqPool]

theorem score_increment (D : Step M → ℝ) (n : ℕ) :
    score D (n+1) ≤ score D n + 4*M.flow (fun e => D e*meanAt D n e.1) +
      4*M.flow (fun e => D e^2) - energy (meanAt D n)/2 := by
  let F := meanAt D n
  have he : 2*M.flow (fun e => D e*F (toPt e)) ≤
      2*M.flow (fun e => D e*F e.1)+2*M.flow (fun e => D e^2)+energy F/2 := by
    rw [energy,← Avg.scale,← Avg.scale,← Avg.scale,← Avg.div,← Avg.add,← Avg.add]
    apply M.flow.mono
    intro e
    unfold grad fromPt
    nlinarith only [sq_nonneg (F (toPt e)-F e.1-2*D e)]
  unfold score
  rw [meanSq_succ]
  unfold F at he
  linarith only [he,inc_sq D n,evolution D n]

theorem score_next (D : Step M → ℝ) (n : ℕ)
    (hh : M.flow (fun e => D e*meanAt D n e.1) ≤ C * √(energy (meanAt D n)) + X) :
    score D (n+1) ≤ score D n + (8*C^2 + 4*M.flow (fun e => D e^2)+4*X) := by
  have hp := sq_nonneg (√(energy (meanAt D n)) - 4*C)
  apply (score_increment _ _).trans
  nlinarith only [hp,hh,Real.sq_sqrt (energy_nn (meanAt D n))]

end Dyson.Core.Traverse
