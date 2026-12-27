module
public import Dyson.Core.Pointed.Weights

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

def value (a : Root M) := Refresh.F M.p M.z a.x a.B a.i
def martingale (e : Step M) := dx e + M.z*value (toPt e) - value (fromPt e)
def total (M : Model) (f : Cover M) := weigh M.p M.h f / M.V
def response (M : Model) := Arc.sampleGain M.hL M.p M.z M.n
def corr (M : Model) (k : ℕ) := M.flow fun e => dx e * (P^[k] mean) (toPt e)
def approx (M : Model) (k : ℕ) :=
  M.flow (fun e => dx e^2) + 2*M.z * ∑ j ∈ Finset.range k, M.z^j * corr M j

theorem total_mono {f g : Cover M}
    (hg : ∀ x B, Revelation.Closed (play (logbook x)) B → f x B ≤ g x B) :
    total M f ≤ total M g :=
  div_le_div_of_nonneg_right (weigh_mono M.hp M.field.le hg) M.Vpos.le
theorem total_scale (M : Model) (f : Cover M) (c : ℝ) :
    total M (fun x B => c*f x B) = c*total M f := by
  change weigh _ _ (c • f) / _ = _
  rw [map_smul,smul_eq_mul,mul_div_assoc];rfl
theorem total_add (M : Model) (f g : Cover M) :
    total M (fun x B => f x B + g x B) = total M f + total M g := by
  change weigh _ _ (f+g) / _ = _
  rw [map_add,add_div];rfl
theorem total_sum (M : Model) (s : Finset β) (f : β → Cover M) :
    total M (fun x B => ∑ i ∈ s, f i x B) = ∑ i ∈ s, total M (f i) := by
  unfold total
  rw [← sum_div,← map_sum]
  congr 2;funext x B;simp only [Finset.sum_apply]

theorem response_eq (M : Model) :
    response M = total M (fun x B => Arc.gain M.z (panel M.p x B)) :=
  sample_eq M.hL M.hp _ _

theorem corr_eq (M : Model) (k : ℕ) :
    corr M k = total M (terms M.p · · k) := by
  have he (k : ℕ) (a : Root M) : (P^[k] mean) a = lag M.p a.x a.B k a.i := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',P,lag]
      exact congrArg (fun f => M.Fresh f) (funext fun y => ih (a.arrive y))
  simp only [corr,he]
  exact pool_sum (G:=fun x B => terms M.p x B k) fun _ _ _ => rfl

theorem approx_eq (M : Model) (k : ℕ) :
    approx M k = truncate M.n M.L M.p M.h k := by
  change _ = total M (partialGain M.p M.z k)
  have he := total_add M (fun x B => energy M.p (Refresh.delta x B))
    (fun x B => 2*M.z * ∑ j ∈ Finset.range k, M.z^j*terms M.p x B j)
  rw [show total M (partialGain M.p M.z k) = _ from he,total_scale,
    total_sum M _ (fun j x B => M.z^j*terms M.p x B j)]
  simp only [total_scale,← corr_eq,approx,one_step]
  rfl

theorem truncate_error (M : Model) (k : ℕ) :
    |response M - approx M k| ≤ M.z^(k+1) * (rate M.temp + response M / (1-M.z)) := by
  rw [approx_eq]
  apply (truncated M.hL M.hp M.field M.n k).trans
  exact mul_le_mul_of_nonneg_left (add_le_add ((one_step M).symm.le.trans (dx_second M)) le_rfl)
    (pow_nonneg M.hz.1 _)

end Dyson.Core.Pointed
