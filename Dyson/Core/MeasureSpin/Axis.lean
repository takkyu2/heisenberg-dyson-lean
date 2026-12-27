module
public import Dyson.Core.MeasureSpin.Concentration

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}
open Exposure Bridge
variable {R m : ℕ} {b : ℝ} {U : Finset (Finset (Site L))}
open Filter
variable {C η ε : ℝ} {N : ℕ}

open NormedSpace

theorem zero_op (L : ℕ) [NeZero L] (s : ℝ) :
    torusOp L s 0 = (s:ℂ) • exchange bond 0 := by
  simp only [torusOp,exponentOp,pair_bond,exchange,Complex.ofReal_zero,zero_smul,zero_add]

theorem diag_seam (hs : 0 ≤ s) (g : Spin (Site L) → ℝ) :
    seamSum s (diagonal g) 0 = ∑ σ, spinMass s σ * g σ := by
  apply (seamSum_hasSum hs _ 0).unique
  have he := hasSum_sum (s := univ) (fun σ _ => (spinMass_hasSum hs σ).mul_right (g σ))
  convert he using 1
  funext ω
  unfold seamMoment
  rw [Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hh : paint (run bond ω) σ = σ
  · simp [closedWeight,hh]
  · simp [closedWeight,hh,Ne.symm hh]

theorem diag_average (hs : 0 ≤ s) (g : Spin (Site L) → ℝ) :
    (trace (diagonal (fun σ => (g σ:ℂ)) * exp (torusOp L s 0))).re /
      trExp (torusOp L s 0) = ∑ σ, spinLaw s 0 σ * g σ := by
  have he := seamSum_base 1 s (by simpa using hs) (diagonal g)
  have hd : complexify (diagonal g) = diagonal (fun σ => (g σ:ℂ)) := by
    ext i j; by_cases h : i=j <;> simp [complexify,diagonal_apply,h]
  rw [one_mul,hd,diag_seam hs,seamZ,one_mul,partition,hamiltonian,smul_smul,
    neg_mul_neg,Complex.ofReal_one,one_mul] at he
  simp only [twist,Complex.ofReal_zero,mul_zero,zero_div] at he
  have hh := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← zero_op] at hh
  simp only [spinLaw,zero_mul,Real.exp_zero,mul_one,div_mul_eq_mul_div,← sum_div,
    fieldZ_trace L hs,← hh,mul_div_mul_left _ _ (show vacuum (Edge L) s ≠ 0 from Real.exp_ne_zero _)]

theorem uniform_commute (L : ℕ) [NeZero L] (s : ℝ) (A : Two) :
    Commute (global (Site L) A) (exp (torusOp L s 0)) := by
  rw [zero_op]
  apply Commute.exp_right
  apply Commute.smul_right
  unfold Commute SemiconjBy exchange
  rw [Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun i _ => (global_commute _ _).eq

def orient (V : Twoˣ) (A : Op α) := global α V * A * global α (↑V⁻¹)

theorem axis_average (hs : 0 ≤ s) (V : Twoˣ) (g : Spin (Site L) → ℝ) :
    (trace (orient V (diagonal (fun σ => (g σ:ℂ))) * exp (torusOp L s 0))).re /
      trExp (torusOp L s 0) = ∑ σ, spinLaw s 0 σ * g σ := by
  rw [orient,mul_assoc _ (global _ (↑V⁻¹)),(uniform_commute _ _ _).eq,← mul_assoc,
    trace_mul_comm _ (global _ (↑V⁻¹)),← mul_assoc,← mul_assoc,global_mul,Units.inv_mul,
    global_one,one_mul,diag_average hs]

def axisTail (s : ℝ) (V : Twoˣ) (f : Site L → ℝ) (t : ℝ) :=
  (trace (orient V (diagonal (fun σ => (if t < |Df f σ| then (1:ℂ) else 0))) *
    exp (torusOp L s 0))).re / trExp (torusOp L s 0)

theorem axisTail_eq (hs : 0 ≤ s) (V : Twoˣ) (f : Site L → ℝ) (t : ℝ) :
    axisTail s V f t = tail s f t := by
  have he := axis_average hs V (fun σ => if t < |Df f σ| then 1 else 0)
  simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] at he
  rw [axisTail,he,tail,Dyson.Core.prob,tsum_fintype]
  exact sum_congr rfl fun σ _ => by simp [Set.indicator,mul_ite]

end Dyson.Core.MeasureSpin
