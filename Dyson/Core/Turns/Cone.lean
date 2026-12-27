module
public import Dyson.Core.Turns.Atoms

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {s : Frame α L}

def Sum (K P : M α) := ∀ i j, HasSum (fun n : ℕ => (K^n) i j) (P i j)

theorem entry_sum {F : ℕ → M α} (h : HasSum F X) (i j : α) :
    HasSum (fun n => F n i j) (X i j) :=
  h.mapL (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem link.mass (h : link s i j a b c u v) : 0 ≤ a ∧ 0 ≤ u ∧ 0 ≤ v := by
  refine ⟨by simpa using h 1 0 0 0 0 (by intros; simp),?_,?_⟩
  · simpa using h 0 0 0 1 0 (by intros; simp [le_of_lt (exp_pos _)])
  simpa using h 0 0 0 0 1 (by intros; simp [le_of_lt (exp_pos _)])

theorem link.pos (h : link s i j a b c u v) : Positive a b c := by
  refine positive_of_par h.mass.1 (fun t => ?_)
  have he := h (t^2) (2*t) 1 0 0 (by
    intro d _ e _
    linarith [sq_nonneg (t+e)])
  unfold par; linarith

theorem Bound.power (h : Bound s K X Y H D) (n : ℕ) :
    Bound s (K^n) (driftN K X n) (costN K X Y n) (H^n) (D^n) := by
  induction n with
  | zero => simpa [driftN,costN] using Bound.one s
  | succ n ih => simp only [pow_succ,driftN,costN]; exact ih.mul h

open scoped Matrix.Norms.Operator

def past (K X : M α) := (1-K)⁻¹*X*(1-K)⁻¹
def spread (K X Y : M α) :=
  ((2:ℝ) • ((1-K)⁻¹*X*(1-K)⁻¹*X) + (1-K)⁻¹ * Y)*(1-K)⁻¹

theorem Bound.sum (h : Bound s K X Y H D) (hk : ‖K‖ < 1) (hu : IsUnit (1-K).det)
    (hp : Sum H B) (hm : Sum D C) :
    Bound s (1-K)⁻¹ (past K X) (spread K X Y) B C := by
  intro i j l m n p q hf
  have hh := (((((entry_sum (sum_power hk hu) i j).mul_left l).add
    ((entry_sum (sum_drift X hk hu) i j).mul_left m)).add
    ((entry_sum (sum_cost X Y hk hu) i j).mul_left n)).add
    ((hp i j).mul_left p)).add ((hm i j).mul_left q)
  exact ge_of_tendsto' hh.tendsto_sum_nat (fun _ => sum_nonneg fun k _ => h.power k i j l m n p q hf)

end Dyson.Core.Turns
