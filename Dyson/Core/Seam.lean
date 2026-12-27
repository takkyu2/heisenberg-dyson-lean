module
public import Dyson.Core.Transverse

/-! The two real, nonnegative seam weights and the real partition at
zero twist. The spin immediately to the right of the seam is the summation
variable. The spin on the other side is obtained by transporting it. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

abbrev RealOp (α : Type) := Matrix (Spin α) (Spin α) ℝ

variable {α : Type}

def complexify (M : RealOp α) : Op α := Matrix.of fun σ τ => (M σ τ : ℂ)

variable [Fintype α]

def longitudinal (α : Type) [Fintype α] (h : ℝ) : RealOp α :=
  Matrix.diagonal (fun σ => Real.exp (h * mag σ))

def xEntry (h : ℝ) (i j : Bool) :=
  (Real.exp (h/2) + (if i = j then 1 else -1) * Real.exp (-(h/2))) / 2

def transverse (α : Type) [Fintype α] (h : ℝ) : RealOp α :=
  Matrix.of fun σ τ => ∏ i, xEntry h (σ i) (τ i)

@[simp] theorem complexify_z (h : ℝ) :
    complexify (longitudinal α h) = field α h := by
  ext σ τ
  by_cases hστ : σ = τ <;> simp [complexify, longitudinal, field, Matrix.diagonal_apply, hστ,
    Complex.ofReal_exp]

@[simp] theorem complexify_y (h : ℝ) :
    complexify (transverse α h) = global α (xField h) := by
  ext σ τ
  simp [complexify, transverse, global, tensor, xEntry, xField, Complex.ofReal_exp, apply_ite (fun x : ℝ => (x:ℂ))]

theorem longitudinal_nonneg (h : ℝ) (σ τ : Spin α) : 0 ≤ longitudinal α h σ τ := by
  rw [longitudinal, Matrix.diagonal_apply]
  split <;> positivity

theorem xEntry_nonneg {h : ℝ} (hh : 0 ≤ h) (i j : Bool) : 0 ≤ xEntry h i j := by
  unfold xEntry
  split
  · positivity
  · have he := Real.exp_le_exp.mpr (show -(h/2) ≤ h/2 by linarith)
    linarith

theorem transverse_nonneg {h : ℝ} (hh : 0 ≤ h) (σ τ : Spin α) :
    0 ≤ transverse α h σ τ :=
  Finset.prod_nonneg (fun _ _ => xEntry_nonneg hh _ _)

variable {L : ℕ} [NeZero L]

def seamMoment (s : ℝ) (M : RealOp (Site L)) (k : ℕ) (ω : History (Edge L)) :=
  prior s ω * ∑ σ, M σ (paint (run bond ω) σ) * (frequency ω σ)^k

def seamSum (s : ℝ) (M : RealOp (Site L)) (k : ℕ) := ∑' ω, seamMoment s M k ω

theorem seamMoment_nonneg {s : ℝ} (hs : 0 ≤ s) {M : RealOp (Site L)}
    (hM : ∀ σ τ, 0 ≤ M σ τ) (k : ℕ) (ω : History (Edge L)) :
    0 ≤ seamMoment s M (2*k) ω := by
  apply mul_nonneg (prior_nonneg hs _)
  exact Finset.sum_nonneg (fun σ _ => mul_nonneg (hM _ _) (Even.pow_nonneg ⟨k, by omega⟩ _))

theorem real_fourierRow (s : ℝ) (M : RealOp (Site L)) (k : ℕ) (ω : History (Edge L)) :
    fourierRow s (amplitude (complexify M)) frequency k ω 0 =
      (seamMoment s M k ω : ℂ) * Complex.I^k := by
  unfold fourierRow seamMoment
  push_cast
  rw [mul_assoc, Finset.sum_mul]
  simp only [fourierTerm, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow,
    mul_assoc, amplitude, complexify, Matrix.of_apply]

theorem seamSum_hasSum {s : ℝ} (hs : 0 ≤ s) (M : RealOp (Site L)) (k : ℕ) :
    HasSum (seamMoment s M k) (seamSum s M k) := by
  have hu := seam_moments (complexify M) hs k
  apply Summable.hasSum
  refine hu.of_norm_bounded (fun ω => ?_)
  rw [seamMoment, norm_mul, Real.norm_eq_abs, abs_of_nonneg (prior_nonneg hs _)]
  apply mul_le_mul_of_nonneg_left _ (prior_nonneg hs _)
  apply (norm_sum_le _ _).trans
  simp [amplitude, complexify]

theorem seamSum_deriv (β t : ℝ) (hs : 0 ≤ β*t) (M : RealOp (Site L)) (k : ℕ) :
    iteratedDeriv k (seamZ β t (complexify M)) 0 =
      (seamSum (β*t) M k : ℂ) * Complex.I^k := by
  apply (seamZ_derivative β t hs (complexify M) k 0).unique
  simp_rw [real_fourierRow]
  exact (Complex.hasSum_ofReal.mpr (seamSum_hasSum hs M k)).mul_right _

theorem seamSum_base (β t : ℝ) (hs : 0 ≤ β*t) (M : RealOp (Site L)) :
    seamZ β t (complexify M) 0 = (seamSum (β*t) M 0 : ℂ) := by
  simpa using seamSum_deriv β t hs M 0

theorem seamSum_second (β t : ℝ) (hs : 0 ≤ β*t) (M : RealOp (Site L)) :
    -iteratedDeriv 2 (seamZ β t (complexify M)) 0 = (seamSum (β*t) M 2 : ℂ) := by
  simp [seamSum_deriv β t hs M 2, Complex.I_sq]

def fieldZ (L : ℕ) [NeZero L] (s h : ℝ) := seamSum s (longitudinal (Site L) h) 0

theorem fieldZ_z (β t : ℝ) (hs : 0 ≤ β*t) (h : ℝ) :
    zGenerating L β t h 0 = (fieldZ L (β*t) h : ℂ) := by
  simpa only [zGenerating, complexify_z, fieldZ] using
    seamSum_base β t hs (longitudinal (Site L) h)

theorem fieldZ_y (β t : ℝ) (hs : 0 ≤ β*t) (h : ℝ) :
    yGenerating L β t h 0 = (fieldZ L (β*t) h : ℂ) := by
  rw [generating_base, fieldZ_z β t hs]

theorem fieldZ_positive {s : ℝ} (hs : 0 ≤ s) (h : ℝ) : 0 < fieldZ L s h := by
  let M := longitudinal (Site L) h
  have hm := (seamSum_hasSum hs M 0).summable
  apply hm.tsum_pos (seamMoment_nonneg hs (longitudinal_nonneg h) 0)
    ⟨0,Fin.elim0⟩
  unfold seamMoment M
  simp [longitudinal, run, word, prior, wordWeight, vacuum]
  apply mul_pos (Real.exp_pos _)
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

end Dyson.Core
