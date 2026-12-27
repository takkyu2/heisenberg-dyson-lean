module
public import Dyson.Core.Window.Batch
public import Dyson.Core.Symmetric.Gates

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {X : ι → Op α} {d : ι → ℝ} {f : Finset ι → Op α}

def packed (X : ι → Op α) (f : Finset ι → Op α) (S : Finset ι) :=
  block S X * f S

def choose (X : ι → Op α) (d : ι → ℝ) (f : Finset ι → Op α) (I : Finset ι) :=
  diff (scaleSet d (packed X f)) I

theorem choose_insert (hc : ∀ i j, Commute (X i) (X j)) (hi : i ∉ I) :
    choose X d f (insert i I) = choose X d f I -
      d i • X i * choose X d (fun A => f (insert i A)) I := by
  rw [choose,scaled_insert _ _ hi,choose,choose,diff,diff,diff,Matrix.smul_mul,Finset.mul_sum]
  congr 2
  apply sum_congr rfl
  intro S hS
  have hs : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  simp only [scaleSet,packed,block_insert hc hs,Matrix.mul_smul,mul_assoc]

theorem gate_step (hc : ∀ i j, Commute (X i) (X j)) (J : Finset ι) (d : ι → ℝ)
    (hi : i ∉ I) : block (insert i I) (gate J d X) =
      gate J d X i * block I (gate J d X) :=
  block_insert (fun _ _ => commute_gate J d (fun k => (commute_gate J d (hc k) _).symm) _) hi

theorem gate_old (X : ι → Op α) (J : Finset ι) (d : ι → ℝ)
    (hi : i ∉ I) : block I (gate (insert i J) d X) = block I (gate J d X) :=
  block_congr fun j hj => by simp [gate,ne_of_mem_of_not_mem hj hi]

theorem expand (hc : ∀ i j, Commute (X i) (X j)) (f : Finset ι → Op α) (d : ι → ℝ)
    (I : Finset ι) :
    choose X d f I = ∑ J ∈ I.powerset, block I (gate J d X) * diff f J := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [choose,scaleSet,packed]
  | @insert i I hi ih =>
    rw [choose_insert hc hi,ih,ih,Finset.mul_sum,← sum_sub_distrib,sum_powerset_insert hi,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro J hJ
    have hj : i ∉ J := fun h => hi (mem_powerset.mp hJ h)
    rw [gate_step hc J d hi,gate_step hc _ _ hi,gate_old X J d hi,diff_insert f hj,
      show gate J d X i = 1 - d i • X i by simp [gate,hj],
      show gate (insert i J) d X i = d i • X i by simp [gate]]
    simp only [mul_sub,sub_mul,one_mul,mul_assoc]; abel

end Dyson.Core.Window
