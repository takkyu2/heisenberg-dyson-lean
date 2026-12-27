module
public import Dyson.Core.Poisson
public import Dyson.Core.Trace

/-! The continuous-time expansion of the Heisenberg matrix exponential.
The scalar clock factor is kept outside the trace. -/

@[expose] public section
noncomputable section
open Matrix NormedSpace
namespace Dyson.Core

def vacuum (E : Type) [Fintype E] (s : ℝ) := Real.exp (-(Fintype.card E*s : ℝ))
def wordWeight (E : Type) [Fintype E] (s : ℝ) (n : ℕ) :=
  vacuum E s * (s^n/n.factorial)

variable {α E : Type} [Fintype E]

theorem word_nonneg (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : 0 ≤ wordWeight E s n := by
  unfold wordWeight vacuum; positivity

theorem prior_count (s : ℝ) (n : ℕ) :
    (∑ _ : Fin n → E, wordWeight E s n) = Clock.poisson (Fintype.card E) s n := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  unfold wordWeight vacuum Clock.poisson
  rw [Nat.cast_pow, mul_pow]
  ring

theorem prior_total (s : ℝ) :
    HasSum (fun n => ∑ _ : Fin n → E, wordWeight E s n) 1 := by
  simp_rw [prior_count]
  exact Clock.poisson_hasSum _ _

variable [Fintype α] [DecidableEq α]

def exchange (bond : E → Lift α) (z : ℂ) : Op α := ∑ e, transport z (bond e)
def hamiltonian (bond : E → Lift α) (t : ℝ) (z : ℂ) : Op α :=
  (-(t:ℂ)) • exchange bond z

def partition (bond : E → Lift α) (β t : ℝ) (B : Op α) (z : ℂ) :=
  trace (B * exp ((-(β:ℂ)) • hamiltonian bond t z))

theorem field_partition (bond : E → Lift α) (β t : ℝ) (h z : ℂ) :
    partition bond β t (field α h) z =
      trace (exp (h • Mz α + (-(β:ℂ)) • hamiltonian bond t z)) := by
  have hc : Commute (Mz α) (exchange bond z) := by
    change Mz α * exchange bond z = exchange bond z * Mz α
    unfold exchange
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun e _ => (Mz_commute z (bond e)).eq)
  have hc' : Commute (h • Mz α) ((-(β:ℂ)) • hamiltonian bond t z) := by
    unfold hamiltonian
    exact (hc.smul_left h).smul_right _ |>.smul_right _
  rw [partition, field_exp, Matrix.exp_add_of_commute _ _ hc']

open scoped Matrix.Norms.Operator in
theorem exp_trace_series (A B : Op α) (s : ℂ) :
    HasSum (fun n : ℕ => s^n/n.factorial * trace (B * A^n)) (trace (B * exp (s • A))) := by
  let φ : Op α →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Spin α) ℂ ℂ).comp
    (LinearMap.mul ℂ (Op α) B)
  have he := (exp_series_hasSum_exp' (𝕂 := ℂ) (s • A)).map φ φ.continuous_of_finiteDimensional
  change HasSum _ (φ (exp (s • A)))
  convert he using 1 <;> try rfl
  funext n
  simp only [Function.comp_apply, smul_pow, map_smul, smul_eq_mul]
  change _ = _ * (_ * trace (B * A^n))
  ring

theorem gibbs_clock (bond : E → Lift α) (β t : ℝ) (B : Op α) (z : ℂ) :
    HasSum (fun n : ℕ => (wordWeight E (β*t) n : ℂ) *
        ∑ w : Fin n → E, seamTrace B z (word bond n w))
      ((vacuum E (β*t) : ℂ) * partition bond β t B z) := by
  rw [partition, hamiltonian, smul_smul, neg_mul_neg]
  have he := (exp_trace_series (exchange bond z) B ((β:ℂ)*t)).mul_left (vacuum E (β*t) : ℂ)
  convert he using 1
  funext n
  unfold exchange wordWeight
  rw [transport_powers, Finset.mul_sum _ _ B, trace_sum]
  simp only [seamTrace_eq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_assoc]

theorem gibbs_cycles (bond : E → Lift α) (β t : ℝ) (h z : ℂ) :
    HasSum (fun n : ℕ => (wordWeight E (β*t) n : ℂ) *
        ∑ w : Fin n → E, cycleTrace h z (word bond n w))
      ((vacuum E (β*t) : ℂ) * partition bond β t (field α h) z) := by
  simpa only [← seamTrace_eq, trace_cycles] using gibbs_clock bond β t (field α h) z

theorem gibbs_zero (bond : E → Lift α) (β t : ℝ) :
    HasSum (fun n : ℕ => (wordWeight E (β*t) n : ℂ) *
      ∑ w : Fin n → E, (2:ℂ)^Fintype.card (Cycle (word bond n w)))
      ((vacuum E (β*t) : ℂ) * trace (exp ((-(β:ℂ)) • hamiltonian bond t 0))) := by
  simpa only [partition, ← seamTrace_eq, one_mul, trace_zero] using
    gibbs_clock bond β t 1 0

end Dyson.Core
