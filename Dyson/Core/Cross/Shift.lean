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

def shifted (x : Site L) := reindexAlgEquiv ℂ ℂ (shiftSpin x).symm

theorem placed (x y : Site L) (T : Two) : shifted x (place y T) = place (x+y) T := by
  ext σ τ
  change Quantum.single y T (shiftSpin x σ) (shiftSpin x τ) =
    Quantum.single (x+y) T σ τ
  simp only [Quantum.single,many,Matrix.of_apply,shift_action]
  conv_rhs => rw [← Equiv.prod_comp (Equiv.addLeft x)]
  exact prod_congr rfl fun i _ => by
    by_cases h : i=y
    · rw [ite_eq_left h,ite_eq_left (show (Equiv.addLeft x) i = x+y by simp [h])]; rfl
    rw [ite_eq_right h,ite_eq_right (show (Equiv.addLeft x) i ≠ x+y by simp [h])]; rfl

theorem shifted_pair (x : Site L) (e : Edge L) :
    shifted x (pair e.1 (tip e)) = pair (shiftEdge x e).1 (tip (shiftEdge x e)) := by
  ext σ τ
  change pair _ _ (shiftSpin x σ) (shiftSpin x τ) = _
  rw [pair_bond,pair_bond]
  simp [shift_paint]

theorem shifted_H (x : Site L) (s h : ℝ) :
    shifted x (torusOp L s h) = torusOp L s h := by
  have hz : shifted x (Mz (Site L)) = Mz (Site L) := by
    rw [← copies_sz,Quantum.copies,map_sum]
    simp_rw [placed]
    exact Equiv.sum_comp (Equiv.addLeft x) (fun y => place y sz)
  simp only [torusOp,exponentOp,map_add,map_smul,map_sum,hz,shifted_pair]
  rw [Equiv.sum_comp (shiftEdge x) (fun e => pair e.1 (tip e))]

theorem shifted_state (x : Site L) (s h : ℝ) (A : Op (Site L)) :
    avg (hot L s h) (shifted x A) = avg (hot L s h) A := by
  have he : shifted x (hot L s h) = hot L s h := by
    exact (exp_map (shifted x).toAlgHom (torusOp L s h)).symm.trans (congrArg exp (shifted_H x s h))
  have ht (Y : Op (Site L)) : trace (shifted x Y) = trace Y :=
    Equiv.sum_comp (shiftSpin x) (fun σ => Y σ σ)
  rw [avg_apply,avg_apply]
  conv_lhs => lhs; arg 1; arg 1; lhs; rw [← he]
  rw [← map_mul,ht]

theorem balanced (s h : ℝ) (T : Two) (g : Noise) (x : Site L) :
    avg (hot L s h) (fieldAt T x g.pattern) = 0 := by
  rw [differences,map_sum]
  refine sum_eq_zero fun u _ => ?_
  rw [map_smul,map_sub,project,add_comm,← placed,shifted_state,sub_self,smul_zero]

end Dyson.Core.Cross
