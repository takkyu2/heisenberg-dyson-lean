module
public import Dyson.Core.Vector.Levels
public import Dyson.Core.Response

@[expose] public section
noncomputable section
namespace Dyson.Core.Vector
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Pin
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P A B H F : Op α} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J : ℝ}


def row (s : ℝ) (P : Op (Site L)) (ω : History (Edge L)) :=
  prior s ω * obs (fun i => ((run bond ω).disp i:ℝ)) (run bond ω) P /
    ((L:ℝ)^3 * fieldZ L s 0)

def stress (s : ℝ) (P : Op (Site L)) :=
  (-iteratedDeriv 2 (seamZ 1 s P) 0).re / ((L:ℝ)*fieldZ L s 0)

theorem row_eq (s : ℝ) (P : Op (Site L)) (ω : History (Edge L)) :
    row s P ω = (-fourierRow s (amplitude P) frequency 2 ω 0).re /
      ((L:ℝ)*fieldZ L s 0) := by
  rw [row,obs,current_Z,← mul_assoc,← mul_assoc]
  simp only [trace,diag_apply,Matrix.mul_diagonal,mul_transport,zero_mul,Complex.exp_zero,mul_one,
    fourierRow,fourierTerm,amplitude,frequency,Complex.ofReal_zero,Complex.ofReal_div,
    Complex.ofReal_natCast,mul_pow,Complex.I_sq,mul_neg,mul_one,sum_neg_distrib,
    neg_neg,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_pow]
  simp only [Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem rows (hs : 0 ≤ s) (P : Op (Site L)) : HasSum (row s P) (stress s P) := by
  have he := (Complex.hasSum_re (seamZ_derivative 1 s (by simpa) P 2 0).neg).div_const
    ((L:ℝ)*fieldZ L s 0)
  simpa only [stress,one_mul,funext (row_eq s P)] using he

theorem stress_add (hs : 0 ≤ s) (P Q : Op (Site L)) :
    stress s (P+Q) = stress s P + stress s Q := by
  refine (rows hs _).unique ?_
  convert (rows hs P).add (rows hs Q) using 1
  funext ω
  simp only [row,obs,add_mul,trace_add,Complex.add_re,mul_add,add_div]

theorem stress_smul (hs : 0 ≤ s) (c : ℝ) (P : Op (Site L)) :
    stress s ((c:ℂ) • P) = c * stress s P := by
  refine (rows hs _).unique ?_
  convert (rows hs P).mul_left c using 1
  funext ω
  simp only [row,obs,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem stress_zero (hs : 0 ≤ s) : stress s (0 : Op (Site L)) = 0 := by
  simpa using stress_smul hs 0 (0 : Op (Site L))

theorem stress_sum {γ : Type} (hs : 0 ≤ s) (u : Finset γ) (f : γ → Op (Site L)) :
    stress s (∑ i ∈ u, f i) = ∑ i ∈ u, stress s (f i) := by
  induction u using Finset.induction_on with
  | empty => simp [stress_zero hs]
  | @insert i u hi ih => rw [sum_insert hi,sum_insert hi,stress_add hs,ih]

def kZ (L : ℕ) [NeZero L] (s r q : ℝ) := stress s (sector (Site L) r q)
def kY (L : ℕ) [NeZero L] (s r q : ℝ) := stress s (rev (sector (Site L) r q))
def kS (L : ℕ) [NeZero L] (s r q : ℝ) := kZ L s r q + 2*kY L s r q

theorem kS_shift (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hw : w r q ≠ 0) :
    kS L s r q = kS L s r (q+1) := by
  unfold kS kZ kY
  refine ((rows hs _).add ((rows hs _).mul_left 2)).unique ?_
  convert (rows hs (sector (Site L) r (q+1))).add
    ((rows hs (rev (sector (Site L) r (q+1)))).mul_left 2) using 1
  funext ω
  have he := obs_shift (run bond ω) (fun i => ((run bond ω).disp i:ℝ)) r q hw
  dsimp only [row] at *
  simp only [show ∀ a b c d : ℝ, a*b/c + 2*(a*d/c) = a*(b+2*d)/c by intros; ring,he]

theorem kZ_eq (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r q : ℝ) :
    w r q * (kZ L s r q - kZ L s r (q+1)) + w r (q-1) * (kZ L s r q - kZ L s r (q-1)) =
      4 * (kZ L s r q - kY L s r q) := by
  unfold kZ kY
  have h := rows hs (sector (Site L) r q)
  refine (((h.sub (rows hs _)).mul_left (w r q)).add
    ((h.sub (rows hs _)).mul_left (w r (q-1)))).unique ?_
  convert (h.sub (rows hs (rev (sector (Site L) r q)))).mul_left 4 using 1
  funext ω
  have he := obs_eq (run bond ω) (fun i => ((run bond ω).disp i:ℝ)) r q
  dsimp only [row] at *
  linear_combination (prior s ω / ((L:ℝ)^3 * fieldZ L s 0)) * he

end Dyson.Core.Vector
