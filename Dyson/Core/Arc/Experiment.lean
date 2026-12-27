module
public import Dyson.Core.Arc.Splice

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]


/-- Determinant test of an affine compression. -/
def Test (f : Aug α → ℝ) := ∃ (ι : Type) (i : Fintype ι) (j : DecidableEq ι) (c : ℝ)
    (D : M ι) (P : Matrix ι (Ext α) ℝ) (Q : Matrix (Ext α) ι ℝ),
    letI := i; letI := j; ∀ X, f X = c * (D + P * X * Q).det

theorem Test.blend {f : Aug α → ℝ} (hf : Test f) {X Y : Aug α} (h : Linked X Y) (p : ℝ) :
    f (Network.blend p X Y) = (1-p)*f X + p*f Y := by
  obtain ⟨ι,hi,hj,c,D,P,Q,he⟩ := hf
  rw [he,det_gate h,he,he]
  ring

theorem Test.left {f : Aug α → ℝ} (hf : Test f) (A : Aug α) :
    Test (fun X => f (splice A X)) := by
  obtain ⟨ι,hi,hj,c,D,P,Q,he⟩ := hf
  refine ⟨ι,hi,hj,c,D+P*(A*endpt α)*Q,P*(A*unit α+endpt α),Q,fun X => ?_⟩
  dsimp only
  rw [he,splice_right,Matrix.mul_add,Matrix.add_mul,← add_assoc]
  simp only [Matrix.mul_assoc]

theorem Test.right {f : Aug α → ℝ} (hf : Test f) (A : Aug α) :
    Test (fun X => f (splice X A)) := by
  obtain ⟨ι,hi,hj,c,D,P,Q,he⟩ := hf
  refine ⟨ι,hi,hj,c,D+P*(endpt α*A)*Q,P,(unit α*A+endpt α)*Q,fun X => ?_⟩
  dsimp only
  rw [he,splice_left,Matrix.mul_add,Matrix.add_mul,← add_assoc]
  simp only [Matrix.mul_assoc]

structure Experiment (t : Trial α Ω) where
  path : Ω → Lift α
  fresh : Finset α → Ω → Aug α
  record : ∀ r, t.wire r = move (path r).perm
  exposed : ∀ B r i, i ∈ B → (path (t.view B r)).disp i = (path r).disp i
  exact : ∀ B (f : Ω → Aug α → ℝ), (∀ r, Test (f r)) →
    ∑ r, t.wt r * f (t.view B r) (raw (path r) B) =
      ∑ r, t.wt r * f (t.view B r) (fresh B (t.view B r))
  transition : ∀ B r, kernel (fresh B r) = blind B * (t.fresh B r).kernel

  finish : ∀ B r, kernel (fresh B r) * blind (t.next B r) = kernel (fresh B r)

namespace Experiment
variable {t : Trial α Ω} {u : Trial α Ψ} (a : Experiment t) (b : Experiment u)

theorem next (B : Finset α) (r : Ω) : t.next B r = forward (a.path r) B := by
  rw [Trial.next,a.record]; rfl

theorem at_seen (B : Finset α) (r : Ω) (hi : i ∈ B) :
    (a.path (t.view B r)).perm i = (a.path r).perm i := by
  have he := (t.seen B r i hi).1
  rw [a.record,a.record] at he
  exact he.symm


end Experiment

end Dyson.Core.Arc
