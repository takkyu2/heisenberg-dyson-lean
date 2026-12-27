module
public import Dyson.Core.Disk.Channel
public import Dyson.Core.Bounds

@[expose] public section
noncomputable section
namespace Dyson.Core.Disk
open Finset Matrix HalfPlane Complex Function
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {w : Equiv.Perm α → ℝ} {x y : α → ℂ} {u v a b c : ℂ} {M : α → Two}

variable {L : ℕ} [NeZero L] {s : ℝ}
theorem complex_clock (hs : 0 ≤ s) (f : Equiv.Perm (Site L) → ℂ) :
    HasSum (fun ω : History (Edge L) => (prior s ω:ℂ) * f (run bond ω).perm)
      (∑ π, (priorPerm L s π:ℂ) * f π) := by
  have hr := Complex.hasSum_ofReal.mpr (torus_distribution hs (fun π => (f π).re))
  have hi := Complex.hasSum_ofReal.mpr (torus_distribution hs (fun π => (f π).im))
  have he := hr.add (hi.mul_right I)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,← sum_add_distrib,
    mul_assoc,← mul_add,Complex.re_add_im] at he
  exact he

theorem perm_clock (hs : 0 ≤ s) (B : Op (Site L)) :
    functional (priorPerm L s) B = (vacuum (Edge L) s:ℂ) *
      trace (B * NormedSpace.exp (torusOp L s 0)) := by
  have h := complex_clock hs (fun π : Equiv.Perm (Site L) => trace (B * transport 0 (plain π)))
  have h' := h.sigma (fun n => hasSum_fintype (fun w : Fin n → Edge L =>
    (prior s ⟨n,w⟩:ℂ) * trace (B * transport 0 (plain (run bond ⟨n,w⟩).perm))))
  apply h'.unique
  have he := gibbs_clock (bond (L := L)) 1 s B 0
  have hu : torusOp L s 0 = (-(1:ℂ)) • hamiltonian bond s 0 := by
    simpa using torusOp_eq L 1 s 0
  rw [one_mul,partition,Complex.ofReal_one,← hu] at he
  convert he using 1
  funext n
  simp only [Finset.mul_sum,prior,run,← seamTrace_eq]
  refine sum_congr (by ext; simp) fun w _ => ?_
  have hp (a : Lift (Site L)) : transport 0 (plain a.perm) = transport 0 a := by
    ext σ τ
    simp only [transport_apply,zero_mul]; rfl
  rw [hp]

theorem strong_clock (hs : 0 ≤ s) {M : Site L → Two} (hm : ∀ i, Strict (M i)) :
    Strong (NormedSpace.exp (torusOp L s 0) * tensor M) := by
  intro x y hx hy
  have he := open_both (clock_free hs) hm hx hy
  rw [perm_clock hs] at he
  rw [mul_assoc,trace_mul_comm]
  exact right_ne_zero_of_mul he

end Dyson.Core.Disk
