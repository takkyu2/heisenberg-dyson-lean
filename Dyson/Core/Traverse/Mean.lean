module
public import Dyson.Core.Traverse.Path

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

def meanAt (D : Step M → ℝ) (n : ℕ) (a : Root M) :=
  draw M.Fresh n fun l => addUp D n (a,l)

def meanSq (D : Step M → ℝ) (n : ℕ) := law M n fun w => addUp D n w^2

def sqPool (F : Root M → ℝ) := M.pool fun a => F a^2

theorem meanSq_nn (D : Step M → ℝ) (n : ℕ) : 0 ≤ meanSq D n :=
  (law M n).ge fun _ => sq_nonneg _

theorem sqPool_nn (F : Root M → ℝ) : 0 ≤ sqPool F := M.pool.ge fun _ => sq_nonneg _

@[simp] theorem mean_zero (D : Step M → ℝ) (a : Root M) : meanAt D 0 a = 0 := rfl

@[simp] theorem meanSq_zero (D : Step M → ℝ) : meanSq D 0 = 0 := by
  change law M 0 (fun _ => (0:ℝ)^2) = 0;simp

theorem meanAt_bound (D : Step M → ℝ) (n : ℕ) : sqPool (meanAt D n) ≤ meanSq D n :=
  M.pool.mono fun a => (draw M.Fresh n).square (fun l => addUp D n (a,l))

theorem meanAt_succ (D : Step M → ℝ) (n : ℕ) (a : Root M) :
    meanAt D (n+1) a = M.Fresh (fun y => D (a,y)) + P (meanAt D n) a := by
  change M.Fresh (fun y => draw M.Fresh n fun l =>
    D (a,y) + addUp D n (a.arrive y,l)) = _
  simp only [Avg.add,Avg.const]
  rfl

def inc (D : Step M → ℝ) (n : ℕ) (a : Root M) := meanAt D (n+1) a - meanAt D n a

theorem inc_succ (D : Step M → ℝ) (n : ℕ) (a : Root M) :
    inc D (n+1) a = P (inc D n) a := by
  rw [inc,meanAt_succ,meanAt_succ D n,add_sub_add_left_eq_sub]
  unfold Pointed.P inc;rw [Avg.sub]

theorem inc_sq (D : Step M → ℝ) (n : ℕ) :
    sqPool (inc D n) ≤ M.flow (fun e => D e^2) := by
  induction n with
  | zero =>
    rw [flow_eq];apply M.pool.mono
    intro a
    simp only [inc,meanAt_succ,mean_zero,Pointed.P,Avg.const,add_zero,sub_zero]
    exact M.Fresh.square _
  | succ n ih =>
    apply le_trans _ ih
    rw [sqPool,sqPool,← flow_end (fun a => inc D n a^2),flow_eq]
    apply M.pool.mono
    intro a
    rw [inc_succ]
    exact M.Fresh.square _

theorem meanSq_succ (D : Step M → ℝ) (n : ℕ) :
    meanSq D (n+1) = M.flow (fun e => D e^2) +
      2*M.flow (fun e => D e*meanAt D n (toPt e)) + meanSq D n := by
  rw [meanSq,law_succ]
  simp only [add_cons,add_sq,Avg.add,Avg.const,Avg.scale]
  rw [law_split (fun w => addUp D n w^2)]
  have he (e : Step M) : 2*D e * (draw M.Fresh n fun l => addUp D n (path e l)) =
      2*(D e*meanAt D n (toPt e)) := by rw [mul_assoc];rfl
  simp only [he,Avg.scale];rfl

end Dyson.Core.Traverse
