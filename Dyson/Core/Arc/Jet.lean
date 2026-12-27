module
public import Dyson.Core.Arc.Spin

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Dyson.Core.Vector
abbrev Plane (α : Type) := Spin α × Fin 3

def jet (x : ℝ) : M (Fin 3) := !![1,x,x^2;0,1,2*x;0,0,1]

theorem jet_add (x y : ℝ) : jet (x+y) = jet x * jet y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jet,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem jet_zero : jet 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jet,Matrix.one_apply]

def liftM (a : Lift α) : M (Plane α) :=
  Matrix.of fun i j => if j.1 = paint a i.1 then jet (current a i.1) i.2 j.2 else 0

@[simp] theorem liftM_idle (α : Type) [Fintype α] [DecidableEq α] :
    liftM (idle α) = 1 := by
  ext ⟨σ,i⟩ ⟨τ,j⟩
  have he : current (idle α) σ = 0 := by simp [current,idle]
  simp only [liftM,Matrix.of_apply,paint_idle,he,jet_zero,Matrix.one_apply,Prod.mk.injEq]
  by_cases h : σ = τ <;> simp [h,Ne.symm]

theorem liftM_follow (a b : Lift α) :
    liftM (Dyson.Core.follow a b) = liftM a * liftM b := by
  ext ⟨σ,i⟩ ⟨τ,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single (paint a σ)]
  · simp only [liftM,Matrix.of_apply,paint_follow,current_follow,jet_add,Matrix.mul_apply,ite_true]
    by_cases h : τ = paint b (paint a σ) <;> simp [h]
  intro ρ hn
  simp [liftM,hn]

def extract (k : Fin 3) (P : Op α) : M (Plane α) →ₗ[ℝ] ℝ where
  toFun A := ∑ σ, ∑ τ, (P σ τ).re * A (σ,0) (τ,k)
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' r _ := by simp [Finset.mul_sum,mul_left_comm r]

theorem extract_apply (k : Fin 3) (P : Op α) (a : Lift α) :
    extract k P (liftM a) = ∑ σ, (P σ (paint a σ)).re * jet (current a σ) 0 k := by
  change (∑ σ, ∑ τ, (P σ τ).re * liftM a (σ,0) (τ,k)) = _
  simp [liftM,mul_ite]

theorem mass_extract (P : Op α) (a : Lift α) :
    extract 0 P (liftM a) = (trace (P * transport 0 a)).re := by
  rw [extract_apply]
  simp [trace,mul_transport,jet]

theorem obs_extract (P : Op α) (a : Lift α) :
    extract 2 P (liftM a) = obs (d a) a P := by
  rw [extract_apply,obs,show Z (d a) = diagonal (fun σ => (current a σ:ℂ)) from current_Z a,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp [trace,mul_transport,mul_diagonal,jet,sq]
  simp only [mul_assoc]

end Dyson.Core.Arc
