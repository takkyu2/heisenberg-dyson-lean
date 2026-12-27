module
public import Dyson.Core.Pointed.Response

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {n k m q j r : ℕ} {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {U V : Root M → ℝ}

theorem corrector (a : Root M) : value a = mean a + M.z * P value a :=
  harmonic M.hp M.hz a.closed a.i

theorem centered (a : Root M) : M.Fresh (fun y => martingale (a,y)) = 0 := by
  change M.Fresh (fun y => a.dx y + M.z*value (a.arrive y) - value a) = 0
  rw [Avg.sub,Avg.add,Avg.scale,Avg.const]
  exact sub_eq_zero.mpr (corrector a).symm

theorem orthogonal (U : Root M → ℝ) :
    M.flow (fun e => martingale e * U (fromPt e)) = 0 := by
  rw [flow_eq]
  change M.pool (fun a => M.Fresh fun y => martingale (a,y) * U a) = 0
  simp only [Avg.mul,centered,zero_mul,Avg.const]

theorem mass_eq (M : Model) :
    M.pool (fun a => value a^2) =
      total M (fun x B => dist2 (Refresh.F M.p M.z x B)) := by
  exact pool_sum (G:=fun x B => dist2 (Refresh.F M.p M.z x B)) fun _ _ _ => rfl

theorem representation (M : Model) :
    response M = M.flow (fun e => dx e ^ 2) +
      2*M.z * M.flow (fun e => dx e * value (toPt e)) := by
  rw [response_eq,one_step]
  have he : M.flow (fun e => dx e * value (toPt e)) = total M (fun x B =>
      tally M.p (Refresh.delta x B * front x B (Refresh.F M.p M.z x B))) :=
    pool_sum (G:=fun x B => tally M.p (Refresh.delta x B * front x B (Refresh.F M.p M.z x B)))
      fun _ _ _ => rfl
  rw [he,← total_scale]
  simp only [gain_expression,total_add]
  rfl

theorem K2 (M : Model) :
    response M = M.flow (fun e => martingale e^2) + (1-M.z^2)*M.pool (fun a => value a^2) := by
  have he : M.flow (fun e => martingale e^2) =
      total M (fun x B => energy M.p (corrected M.p M.z x B)) :=
    pool_sum (G:=fun x B => energy M.p (corrected M.p M.z x B)) fun _ _ _ => rfl
  rw [he,response_eq,mass_eq,← total_scale,← total_add]
  exact congrArg (· / M.V) (equal M (fun _ _ hc => Refresh.K2 M.hp M.hz hc))

theorem potential_bound (M : Model) :
    (1-M.z)*M.pool (fun a => value a^2) ≤ response M := by
  rw [mass_eq,response_eq,← total_scale]
  exact total_mono fun _ _ hc => control M.hp M.hz hc

theorem K3 (M : Model) :
    M.flow (fun e => grad value e ^ 2) ≤ 3*(response M + rate M.temp) := by
  have he : M.flow (fun e => grad value e ^ 2) = total M (fun x B =>
      energy M.p (Refresh.grad x B (Refresh.F M.p M.z x B))) :=
    pool_sum (G:=fun x B => energy M.p (Refresh.grad x B (Refresh.F M.p M.z x B))) fun _ _ _ => rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (response M)) (dx_second M)) (by norm_num : (0:ℝ) ≤ 3))
  rw [he,response_eq]
  have hf : M.flow (fun e => dx e ^ 2) = total M (fun x B => energy M.p (Refresh.delta x B)) :=
    one_step M
  rw [hf,← total_add,← total_scale]
  exact total_mono fun _ _ hc => Refresh.K3 M.hp M.hz hc

end Dyson.Core.Pointed
