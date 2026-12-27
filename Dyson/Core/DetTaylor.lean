module
public import Dyson.Core.DetFlow

/-! The ordered word expansion of every determinant test, at all
complex times, by the entire Taylor series of the matrix exponential. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix NormedSpace

variable {α E ι R : Type} [Fintype α] [DecidableEq α] [Fintype E]
  [Fintype ι] [DecidableEq ι]

def ordered [Semiring R] (F : E → Matrix α α R) : (n : ℕ) → (Fin n → E) → Matrix α α R
  | 0, _ => 1
  | n+1, w => F (w 0) * ordered F n (fun j => w j.succ)

theorem flow_entire {F : E → CM α} (h : ∀ e, Linked 1 (F e))
    (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) :
    Differentiable ℂ (flow F D P Q) := fun t => (flow_deriv h D P Q t).differentiableAt

theorem flow_coeff {F : E → CM α} (h : ∀ e, Linked 1 (F e))
    (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) (n : ℕ) :
    iteratedDeriv n (flow F D P Q) 0 =
      ∑ w : Fin n → E, test D P Q (ordered F n w) := by
  induction n generalizing P with
  | zero => simp [flow, ordered]
  | succ n ih =>
    have hd : deriv (flow F D P Q) = fun t => ∑ e, flow F D (P*F e) Q t :=
      funext fun t => (flow_deriv h D P Q t).deriv
    rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_sum (f := fun e => flow F D (P*F e) Q)
      (fun i _ => (flow_entire h _ _ _).contDiff.contDiffAt)]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp
      (fun w => test D P Q (ordered F (n+1) w)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    rw [ih]
    apply Finset.sum_congr rfl
    intro w _
    simp [Fin.consEquiv, ordered, test, Matrix.mul_assoc]

theorem det_clock_complex {F : E → CM α} (h : ∀ e, Linked 1 (F e))
    (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) (s : ℂ) :
    HasSum (fun n : ℕ => Complex.exp (-(s * Fintype.card E)) * (s^n/n.factorial) *
        ∑ w : Fin n → E, (D + P * ordered F n w * Q).det)
      (D + P * exp (s • gen F) * Q).det := by
  have hu := (Complex.hasSum_taylorSeries_of_entire (flow_entire h D P Q) 0 s).mul_left
    (Complex.exp (-(s * Fintype.card E)))
  simp only [flow_coeff h, sub_zero, smul_eq_mul] at hu
  unfold flow at hu
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hu
  convert hu using 1 <;> try rfl
  funext n
  unfold test
  ring

end Dyson.Core.Network
