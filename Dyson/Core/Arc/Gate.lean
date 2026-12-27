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


def sign (e : Edge L) (i : Site L) : ℝ := if i = e.1 then 1 else if i = tip e then -1 else 0

variable {e : Edge L} {S : Finset (Site L)}

@[simp] theorem step_idle (B : Finset α) (i : α) : step (idle α) B i = 0 := by simp [step,idle,d]

theorem hidden_step (hL : 3 ≤ L) (hx : e.1 ∉ S) (hy : tip e ∉ S) (i : Site L) :
    step (bond e) S i = sign e i * axis e := by
  have hn := endpoints hL e
  by_cases hi : i = e.1
  · subst i; simp [step,d,bond,hx,hn,sign]
  by_cases hj : i = tip e
  · subst i; simp [step,d,bond,hy,hn.symm,sign]
  simp [step,d,bond,hi,hj,sign]

theorem sign_flip (hL : 3 ≤ L) (e : Edge L) (i : Site L) :
    sign e ((bond e).perm.symm i) = -sign e i := by
  have hn := endpoints hL e
  by_cases hi : i = e.1
  · subst i; simp [bond,sign,hn.symm]
  by_cases hj : i = tip e
  · subst i; simp [bond,sign,hn.symm]
  simp [bond,hi,hj,sign,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem sign_work (hL : 3 ≤ L) (hx : e.1 ∉ S) (hy : tip e ∉ S) :
    work (raw (bond e) S) = (axis e:ℝ)^2 := by
  have hn := endpoints hL e
  have he (i : Site L) : step (bond e) S i ^ 2 =
      (if e.1 = i then (axis e:ℝ)^2 else 0) + if tip e = i then (axis e:ℝ)^2 else 0 := by
    rw [hidden_step hL hx hy]
    by_cases hi : i = e.1
    · subst i; simp [hn.symm,sign]
    by_cases hj : i = tip e
    · subst i; simp [hn,hn.symm,sign]
    simp [hi,hj,Ne.symm hi,Ne.symm hj,sign]
  simp only [raw_work,he,sum_add_distrib,Fintype.sum_ite_eq]
  ring

theorem sign_route (hL : 3 ≤ L) (hx : e.1 ∉ S) (hy : tip e ∉ S) (i j : Site L) :
    kernel (raw (bond e) S) i j = kernel (raw (idle _) S) i j + sign e i * -sign e j := by
  have hn := endpoints hL e
  rw [raw_row,raw_row]
  by_cases hi : i = e.1
  · subst i
    by_cases hj : j = e.1 <;> by_cases hk : j = tip e <;>
      simp [bond,idle,sign,hx,hj,hk,hn,Ne.symm]
  by_cases hi' : i = tip e
  · subst i
    by_cases hj : j = e.1 <;> by_cases hk : j = tip e <;>
      simp [bond,idle,sign,hy,hj,hk,hn,Ne.symm]
  simp [bond,idle,sign,hi,hi',Equiv.swap_apply_of_ne_of_ne hi hi']
  split <;> simp_all

theorem gate_linked (hL : 3 ≤ L) (hx : e.1 ∉ S) (hy : tip e ∉ S) :
    Linked (raw (idle _) S) (raw (bond e) S) := by
  refine ⟨Sum.elim (sign e) (fun _ => axis e),Sum.elim (fun j => -sign e j) (fun _ => axis e),?_⟩
  apply block_ext
  · ext i j; exact sign_route hL hx hy _ _
  · funext i
    rw [raw_drift,hidden_step hL hx hy]
    change _ = step (idle _) S i + sign e i * (axis e:ℝ)
    rw [step_idle,zero_add]
  · funext j
    change step (bond e) S _ = step (idle _) S _ + (axis e:ℝ) * -sign e j
    rw [hidden_step hL hx hy,sign_flip hL,step_idle,zero_add,mul_comm]
  rw [sign_work hL hx hy]
  change _ = work (raw (idle _) S) + (axis e:ℝ)*axis e
  simp [sq]

end Dyson.Core.Arc
