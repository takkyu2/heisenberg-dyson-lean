module
public import Dyson.Core.Law

/-! Differentiation of an absolutely convergent Fourier series on ordered
exchange words with a finite set of internal states. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

variable {E ι : Type} [Fintype E] [Fintype ι]

def fourierTerm (c : ℂ) (q : ℝ) (k : ℕ) (x : ℝ) :=
  c * ((q:ℂ)*Complex.I)^k * Complex.exp ((x:ℂ)*((q:ℂ)*Complex.I))

theorem fourierTerm_norm (c : ℂ) (q : ℝ) (k : ℕ) (x : ℝ) :
    ‖fourierTerm c q k x‖ = ‖c‖ * |q|^k := by
  unfold fourierTerm
  rw [← mul_assoc (x:ℂ), ← Complex.ofReal_mul]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I]

theorem fourierTerm_deriv (c : ℂ) (q : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fourierTerm c q k) (fourierTerm c q (k+1) x) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp.mul_const ((q:ℂ)*Complex.I)).cexp).const_mul
    (c * ((q:ℂ)*Complex.I)^k)
  convert h using 1 <;> try rfl
  unfold fourierTerm; rw [pow_succ, Complex.ofReal_one]; ring

variable (s : ℝ) (c : History E → ι → ℂ) (q : History E → ι → ℝ)

def fourierRow (k : ℕ) (ω : History E) (x : ℝ) :=
  (prior s ω : ℂ) * ∑ i, fourierTerm (c ω i) (q ω i) k x

def momentRow (k : ℕ) (ω : History E) :=
  prior s ω * ∑ i, ‖c ω i‖ * |q ω i|^k

def characteristic (k : ℕ) (x : ℝ) := ∑' ω, fourierRow s c q k ω x

theorem fourierRow_deriv (k : ℕ) (ω : History E) (x : ℝ) :
    HasDerivAt (fourierRow s c q k ω) (fourierRow s c q (k+1) ω x) x :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    fourierTerm_deriv (c ω i) (q ω i) k x)).const_mul _

theorem fourierRow_bound (hs : 0 ≤ s) (k : ℕ) (ω : History E) (x : ℝ) :
    ‖fourierRow s c q k ω x‖ ≤ momentRow s c q k ω := by
  rw [fourierRow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (prior_nonneg hs _)]
  apply mul_le_mul_of_nonneg_left _ (prior_nonneg hs _)
  exact (norm_sum_le _ _).trans (by simp only [fourierTerm_norm]; exact le_rfl)

theorem moments_of_linear (hs : 0 ≤ s) {C R : ℝ}
    (hc : ∀ ω i, ‖c ω i‖ ≤ C) (hq : ∀ ω i, |q ω i| ≤ R * ω.1) (k : ℕ) :
    Summable (momentRow s c q k) := by
  refine Summable.of_nonneg_of_le (fun ω => mul_nonneg (prior_nonneg hs _)
    (Finset.sum_nonneg (fun _ _ => by positivity))) (fun ω => ?_)
      ((prior_moment (E := E) hs k).mul_right (Fintype.card ι * C * R^k))
  unfold momentRow
  calc
    _ ≤ prior s ω * ∑ _ : ι, C * (R * ω.1)^k := by
      apply mul_le_mul_of_nonneg_left _ (prior_nonneg hs _)
      refine Finset.sum_le_sum fun i _ => mul_le_mul (hc ω i) ?_ (by positivity)
        ((norm_nonneg _).trans (hc ω i))
      exact pow_le_pow_left₀ (abs_nonneg _) (hq ω i) _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]; ring

theorem characteristic_hasSum (hs : 0 ≤ s) (k : ℕ) (hm : Summable (momentRow s c q k))
    (x : ℝ) : HasSum (fun ω => fourierRow s c q k ω x) (characteristic s c q k x) :=
  (hm.of_norm_bounded (fun ω => fourierRow_bound s c q hs k ω x)).hasSum

theorem characteristic_deriv (hs : 0 ≤ s) (hm : ∀ k, Summable (momentRow s c q k))
    (k : ℕ) (x : ℝ) :
    HasDerivAt (characteristic s c q k) (characteristic s c q (k+1) x) x :=
  hasDerivAt_tsum (hm (k+1)) (fourierRow_deriv s c q k) (fourierRow_bound s c q hs (k+1))
    (characteristic_hasSum s c q hs k (hm k) 0).summable x

theorem characteristic_iterated (hs : 0 ≤ s) (hm : ∀ k, Summable (momentRow s c q k)) (k : ℕ) :
    iteratedDeriv k (characteristic s c q 0) = characteristic s c q k := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext (fun x => (characteristic_deriv s c q hs hm k x).deriv)

end Dyson.Core
