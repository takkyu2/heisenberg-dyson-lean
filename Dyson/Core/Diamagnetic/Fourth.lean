module
public import Dyson.Core.Diamagnetic.Passage

@[expose] public section
noncomputable section
namespace Dyson.Core.Diamagnetic
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Curvature
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι E : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {P Q A B H F : Mat ι} {a : Lift α}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J u v : ℝ}

open Arc Exposure Sweeps HalfPlane Dilute

theorem target_bound (L : ℕ) [NeZero L] (hs : 0 ≤ s) (h : ℝ) (hu : |u| = beam L) :
    target L s h u ≤ Real.exp s * target L s h 0 := by
  have he := trExp_torus L 1 s h
  simp only [one_mul,torusZ,twist,mul_zero,zero_div] at he
  rw [target,target,Complex.ofReal_zero,← he,Complex.ofReal_re,mul_left_comm (Real.exp s)]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (scaled_bound L hs h hu))
    (Real.exp_pos _).le

theorem signal_bound (L : ℕ) [NeZero L] (hs : Bracket s k) (h : ℝ) (hu : |u| = beam L) :
    ∀ᶠ j in atTop, signal L h u (dt s k j) (slices k j) ≤
      2 * Real.exp s * signal L h 0 (dt s k j) (slices k j) := by
  have hh : 0 < target L s h 0 := by rw [signal_zero L hs.pos.le]; exact fieldZ_positive hs.pos.le _
  have ht := (signal_limit L hs h u).sub ((signal_limit L hs h 0).const_mul (2 * Real.exp s))
  filter_upwards [ht.eventually_lt_const (show target L s h u - 2 * Real.exp s * target L s h 0 < 0 by
    linarith [target_bound L hs.pos.le h hu,mul_pos (Real.exp_pos s) hh])] with j hj
  exact le_of_lt (sub_neg.mp hj)

theorem exp_fourth (x : ℝ) : x^4 ≤ 256*(Real.exp x+Real.exp (-x)) := by
  have hp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have he := pow_le_pow_left₀ (show 0 ≤ |x|/4 by positivity)
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) 4
  rw [← Real.exp_nat_mul,div_pow,show |x|^4=x^4 from Even.pow_abs (by decide : Even 4) _,
    show (↑(4:ℕ):ℝ) * (|x|/4) = |x| by push_cast; ring] at he
  linarith

theorem current_fourth (L : ℕ) [NeZero L] (x : ℝ) : x^4 ≤ 4096*((L:ℝ)^3)^2 *
    (Real.exp (beam L*x)+Real.exp ((-beam L)*x)) := by
  have he := exp_fourth (beam L*x)
  rw [← neg_mul,mul_pow] at he
  have hh := congrArg (fun y : ℝ => y^2) (beam_sq L)
  linear_combination 16*((L:ℝ)^3)^2*he - x^4*hh

def colored (a : Lift α) (h : ℝ) (f : ℝ → ℝ) :=
  ∑ σ, longitudinal α h σ (paint a σ) * f (current a σ)

theorem exp_colored (a : Lift α) (h u : ℝ) :
    (trace (field α h * transport u a)).re = colored a h (fun x => Real.exp (u*x)) := by
  rw [seamTrace_eq,← complexify_z]
  simp only [colored,seamTrace,complexify,Matrix.of_apply,← Complex.ofReal_mul,
    ← Complex.ofReal_exp,Complex.re_sum,Complex.ofReal_re]

open Arc Exposure Sweeps HalfPlane Dilute

variable {Ω : Type} [Fintype Ω] {t : Trial α Ω} {p : ℝ}

def moment (a : Experiment t) (h : ℝ) (f : ℝ → ℝ) := ∑ r, t.wt r * colored (a.path r) h f

theorem signal_eq (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (h u : ℝ) :
    signal L h u p n = moment (schedule hL hp n) h (fun x => Real.exp (u*x)) := by
  rw [signal,stage,← polar_schedule hL hp]
  simp only [Experiment.polar,reflect,transpose_sum,transpose_smul,transpose_transpose,
    Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,exp_colored,moment]

theorem moment_four (a : Experiment t) (h : ℝ) (L : ℕ) [NeZero L] :
    moment a h (fun x => x^4) ≤ 4096*((L:ℝ)^3)^2 *
      (moment a h (fun x => Real.exp (beam L*x)) + moment a h (fun x => Real.exp ((-beam L)*x))) := by
  simp only [moment,colored,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun r _ => sum_le_sum fun σ _ => ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (current_fourth L _) (longitudinal_nonneg _ _ _)) (t.pos r))
  exact le_of_eq (by ring)

theorem discrete_fourth (hL : 3 ≤ L) (hs : Bracket s k) (h : ℝ) :
    ∀ᶠ j in atTop, ∀ hp : dt s k j ∈ Set.Icc (0:ℝ) 1,
      let a := schedule hL hp (slices k j)
      moment a h (fun x => x^4) ≤ 16384*Real.exp s*((L:ℝ)^3)^2*moment a h (fun _ => 1) := by
  have hb := beam_pos L
  filter_upwards [signal_bound L hs h (abs_of_pos hb),
    signal_bound L hs h (show |-beam L| = beam L by rw [abs_neg,abs_of_pos hb])] with j hp hm
  intro hv a
  simp only [signal_eq hL hv,zero_mul,Real.exp_zero] at hp hm
  exact (moment_four a h L).trans ((mul_le_mul_of_nonneg_left (add_le_add hp hm)
    (by positivity : 0 ≤ 4096*((L:ℝ)^3)^2)).trans_eq (by unfold a; ring))

end Dyson.Core.Diamagnetic
