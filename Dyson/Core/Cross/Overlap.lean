module
public import Dyson.Core.Cross.Linear

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}
open scoped Kronecker
variable {T : Two}

def overlap (g : Noise) : Family := fun n =>
  Squares.sign g.dir • ∑ x : Site n.val, fieldAt (Squares.axis g.dir) x g.pattern ⊗ₖ
    fieldAt (Squares.axis g.dir) x g.pattern

theorem field_h (ht : Axis T) (x : Site L) (p : Mask) :
    (fieldAt T x p).IsHermitian := by
  rw [field_eq]
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i _ => ((place_h _ ht.hermitian).smul (IsSelfAdjoint.all _)).eq

theorem overlap_h (g : Noise) (n : Size) : (overlap g n).IsHermitian := by
  unfold overlap
  exact (hermitian_sum _ (fun _ => kron_h (field_h (proper _) _ _) (field_h (proper _) _ _))).smul (IsSelfAdjoint.all _)

theorem expand_overlap (g : Noise) : overlap g =
    Squares.sign g.dir •
      ∑ u ∈ g.pattern.support, ∑ v ∈ g.pattern.support,
        (g.pattern u*g.pattern v) • (fun n : Size => couple (Squares.axis g.dir) u v n.val) := by
  funext n
  simp only [overlap,Pi.smul_apply,Finset.sum_apply,couple]
  have he (x : Site n.val) :
      fieldAt (Squares.axis g.dir) x g.pattern ⊗ₖ fieldAt (Squares.axis g.dir) x g.pattern =
        ∑ u ∈ g.pattern.support, ∑ v ∈ g.pattern.support,
          (g.pattern u*g.pattern v) •
            ((place (project u x) (Squares.axis g.dir) - place x (Squares.axis g.dir)) ⊗ₖ
            place (project v x) (Squares.axis g.dir)) := by
    conv_lhs => lhs; rw [differences]
    simp only [field_eq,kron_sum,smul_kronecker,sum_kron,kronecker_smul,
      Finset.smul_sum,smul_smul]
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Site n.val))) (t := g.pattern.support)]
  simp only [Finset.smul_sum]

theorem quiet_overlap (hs : 0 ≤ s) (hc : Uniform s) (g : Noise) : Quiet s (overlap g) := by
  rw [expand_overlap]
  apply Quiet.scale
  exact Quiet.sum _ _ fun u _ => Quiet.sum _ _ fun v _ =>
    (quiet_pair hs hc u v (proper _)).scale _

end Dyson.Core.Cross
