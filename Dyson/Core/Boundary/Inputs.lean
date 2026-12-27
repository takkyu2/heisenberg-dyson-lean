module
public import Dyson.Core.Boundary.Product

@[expose] public section
noncomputable section
namespace Dyson.Core.Boundary
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β γ ι κ ξ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ξ] [DecidableEq ξ] {n m k : ℕ} {s h p : ℝ}

def both (b : ι ⊕ κ ≃ ξ) : Sheet ι n × Sheet κ n ≃ Sheet ξ n where
  toFun u a := Sum.elim (Layer.row u.1 a.1) (Layer.row u.2 a.1) (b.symm a.2)
  invFun x := (fun a => x (a.1,b (.inl a.2)),fun a => x (a.1,b (.inr a.2)))
  left_inv u := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp [Layer.row]
  right_inv x := by
    funext ⟨i,j⟩
    obtain ⟨a|a,rfl⟩ := b.surjective j <;> simp [Layer.row]

@[simp] theorem both_left (b : ι ⊕ κ ≃ ξ) (x : Sheet ι n) (y : Sheet κ n) (i : Fin n) (e : ι) :
    both b (x,y) (i,b (.inl e)) = x (i,e) := by simp [both,Layer.row]

@[simp] theorem both_right (b : ι ⊕ κ ≃ ξ) (x : Sheet ι n) (y : Sheet κ n) (i : Fin n) (e : κ) :
    both b (x,y) (i,b (.inr e)) = y (i,e) := by simp [both,Layer.row]

theorem both_prior (b : ι ⊕ κ ≃ ξ) (x : Sheet ι n) (y : Sheet κ n) (p : ℝ) :
    Switches.prior (fun _ => p) (both b (x,y)) =
      Switches.prior (fun _ => p) x * Switches.prior (fun _ => p) y := by
  unfold Switches.prior
  simp only [Fintype.prod_prod_type]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← Equiv.prod_comp b,Fintype.prod_sum_type]
  simp

theorem both_avg (b : ι ⊕ κ ≃ ξ) (p : ℝ)
    (f : Sheet ι n → ℝ) (g : Sheet κ n → ℝ) (w : Sheet ξ n → ℝ)
    (he : ∀ x y, w (both b (x,y)) = f x * g y) :
    avg (fun _ => p) w = avg (fun _ => p) f * avg (fun _ => p) g := by
  unfold avg
  rw [← Equiv.sum_comp (both b),Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [both_prior,he];ring

def pull (f : ι → ξ) (u : Signals k ξ) : Signals k ι :=
  univ.filter fun z => (z.1,f z.2) ∈ u

@[simp] theorem pull_mem (f : ι → ξ) (u : Signals k ξ) (z : Fin k × ι) :
    z ∈ pull f u ↔ (z.1,f z.2) ∈ u := by simp [pull]

theorem both_record (b : ι ⊕ κ ≃ ξ) (x : Sheet ι (k*m)) (y : Sheet κ (k*m)) :
    pull (fun i => b (.inl i)) (record (both b (x,y))) = record x := by
  ext ⟨i,j⟩
  rw [pull_mem,mem_record,mem_record];simp

end Dyson.Core.Boundary
