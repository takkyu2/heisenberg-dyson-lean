module
public import Dyson.Core.Arc.Experiment
public import Dyson.Core.Arc.Gate

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

namespace Experiment
variable {t : Trial α Ω} {u : Trial α Ψ} (a : Experiment t) (b : Experiment u)

def joinPath (r : Ω × Ψ) := Dyson.Core.follow (a.path r.1) (b.path r.2)
def joinFresh (B : Finset α) (r : Ω × Ψ) :=
  splice (a.fresh B r.1) (b.fresh (t.next B r.1) r.2)

theorem join_exact (B : Finset α) (f : Ω × Ψ → Aug α → ℝ) (hf : ∀ r, Test (f r)) :
    ∑ r, (t.seq u).wt r * f ((t.seq u).view B r) (raw (a.joinPath b r) B) =
      ∑ r, (t.seq u).wt r * f ((t.seq u).view B r) (a.joinFresh b B ((t.seq u).view B r)) := by
  have h₁ (r : Ω) := b.exact (t.next B r)
    (fun j X => f (t.view B r,j) (splice (raw (a.path r) B) X))
    (fun j => (hf _).left _)
  have h₂ (j : Ψ) := a.exact B
    (fun r X => f (r,u.view (t.next B r) j)
      (splice X (b.fresh (t.next B r) (u.view (t.next B r) j))))
    (fun r => (hf _).right _)
  simp only [Trial.next_seen] at h₂
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Trial.seq,Trial.joint,Trial.reveal,joinPath,joinFresh,raw_splice,← a.next,
    Trial.next_seen,mul_assoc,← Finset.mul_sum,h₁]
  simp only [Finset.mul_sum,mul_left_comm (t.wt _) (u.wt _)]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [← Finset.mul_sum,h₂]

def join : Experiment (t.seq u) where
  path := a.joinPath b
  fresh := a.joinFresh b
  record r := by
    change Exposure.follow (t.wire r.1) (u.wire r.2) = _
    rw [a.record,b.record]; simp only [Exposure.follow,move,image_empty,empty_union]; rfl
  exposed B r i hi := by
    change (a.path (t.view B r.1)).disp i +
      (b.path (u.view (t.next B r.1) r.2)).disp ((a.path (t.view B r.1)).perm i) = _
    rw [a.exposed _ _ i hi,a.at_seen _ _ hi,b.exposed]
    · rfl
    · rw [a.next]; exact mem_forward.mpr hi
  exact := a.join_exact b
  transition B r := by
    rw [joinFresh,splice_kernel,b.transition,← Matrix.mul_assoc,a.finish,a.transition,
      Matrix.mul_assoc]
    rfl
  finish B r := by
    rw [joinFresh,splice_kernel,Matrix.mul_assoc]
    change _ * (_ * blind (Exposure.image (Exposure.follow _ _) _)) = _
    rw [Exposure.image_follow]
    exact congrArg _ (b.finish _ _)

end Experiment

end Dyson.Core.Arc
