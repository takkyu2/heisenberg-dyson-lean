module
public import Dyson.Core.Cycles

/-! Exact finite traces with a seam and a diagonal twist.
The seam may also be an arbitrary matrix, with its order specified. -/

@[expose] public section
noncomputable section
open Matrix
namespace Dyson.Core

variable {α : Type} [Fintype α] [DecidableEq α]

def Mz (α : Type) [Fintype α] : Op α := diagonal (fun σ => (mag σ : ℂ))
def field (α : Type) [Fintype α] (h : ℂ) : Op α :=
  diagonal (fun σ => Complex.exp (h * (mag σ : ℂ)))

theorem field_exp (h : ℂ) :
    field α h = NormedSpace.exp (h • Mz α) := by
  unfold Mz field
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

omit [DecidableEq α] in
@[simp] theorem field_zero : field α 0 = 1 := by simp [field]

theorem Mz_commute (z : ℂ) (a : Lift α) : Commute (Mz α) (transport z a) := by
  change _ * _ = _ * _
  ext τ σ
  rw [Mz, Matrix.diagonal_mul, Matrix.mul_diagonal, transport_apply]
  split
  next h => rw [h, mag_paint, mul_comm]
  next => simp

def seamTrace (B : Op α) (z : ℂ) (a : Lift α) :=
  ∑ σ : Spin α, B σ (paint a σ) * Complex.exp (z*(current a σ : ℂ))

theorem seamTrace_eq (B : Op α) (z : ℂ) (a : Lift α) :
    trace (B * transport z a) = seamTrace B z a := by
  simp only [trace, diag_apply, mul_transport, seamTrace]

def loopExponent (h z : ℂ) (a : Lift α) (c : Cycle a) : ℂ :=
    h * length a c / 2 + z * displacement a c

def cycleTrace (h z : ℂ) (a : Lift α) :=
    ∏ c : Cycle a, (Complex.exp (loopExponent h z a c) + Complex.exp (-loopExponent h z a c))

theorem seam_fixed (h z : ℂ) (a : Lift α) :
    seamTrace (field α h) z a =
      ∑ b : Cycle a → Bool, Complex.exp
        (h*(mag (colour a b) : ℂ) + z*(current a (colour a b) : ℂ)) := by
  unfold seamTrace
  rw [← colour_sum a (fun σ => Complex.exp (h*(mag σ : ℂ) + z*(current a σ : ℂ)))]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : paint a σ = σ
  · simp [hσ,field,Complex.exp_add]
  · simp [field, hσ,Ne.symm hσ]

omit [DecidableEq α] in
theorem colour_exponent (h z : ℂ) (a : Lift α) (b : Cycle a → Bool) :
    h*(mag (colour a b) : ℂ) + z*(current a (colour a b) : ℂ) =
      ∑ c, (charge (b c) : ℂ) * loopExponent h z a c := by
  rw [colour_mag, colour_current]
  push_cast
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _; unfold loopExponent; ring

theorem trace_cycles (h z : ℂ) (a : Lift α) :
    trace (field α h * transport z a) = cycleTrace h z a := by
  rw [seamTrace_eq, seam_fixed]
  simp only [colour_exponent, Complex.exp_sum]
  rw [← Fintype.prod_sum (fun c (b : Bool) => Complex.exp
      ((charge b : ℂ) * loopExponent h z a c))]
  unfold cycleTrace
  apply Finset.prod_congr rfl
  intro c _
  simp [charge]

theorem trace_zero (a : Lift α) :
    trace (transport 0 a) = (2:ℂ) ^ Fintype.card (Cycle a) := by
  simpa [cycleTrace, loopExponent, show (1:ℂ)+1=2 by norm_num] using trace_cycles 0 0 a

end Dyson.Core
