module
public import Dyson.Core.Pressure

/-! The spin marginal of the full interacting Gibbs distribution.
All seam fields are real. The thermal weights include exchange
histories with their actual closure condition. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

variable {α : Type} [Fintype α]

theorem mag_bound (σ : Spin α) : |mag σ| ≤ Fintype.card α / (2:ℝ) := by
  rw [mag, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp)

def reverseSpin (α : Type) : Equiv.Perm (Spin α) where
  toFun σ i := !(σ i)
  invFun σ i := !(σ i)
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

@[simp] theorem reverse_mag (σ : Spin α) : mag (reverseSpin α σ) = -mag σ := by
  simp [mag, reverseSpin, neg_div]

omit [Fintype α] in
theorem reverse_paint (a : Lift α) (σ : Spin α) :
    paint a (reverseSpin α σ) = reverseSpin α (paint a σ) := rfl

variable {L : ℕ} [NeZero L]

def closedWeight (s : ℝ) (σ : Spin (Site L)) (ω : History (Edge L)) :=
  if paint (run bond ω) σ = σ then prior s ω else 0

def spinMass (s : ℝ) (σ : Spin (Site L)) := ∑' ω, closedWeight s σ ω

theorem closed_nonneg {s : ℝ} (hs : 0 ≤ s) (σ : Spin (Site L)) (ω : History (Edge L)) :
    0 ≤ closedWeight s σ ω := by
  unfold closedWeight; split
  · exact prior_nonneg hs _
  · exact le_rfl

theorem spinMass_hasSum {s : ℝ} (hs : 0 ≤ s) (σ : Spin (Site L)) :
    HasSum (closedWeight s σ) (spinMass s σ) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (closed_nonneg hs σ) _ (prior_sum hs).summable
  intro ω
  unfold closedWeight
  split
  · exact le_rfl
  · exact prior_nonneg hs _

theorem spinMass_pos {s : ℝ} (hs : 0 ≤ s) (σ : Spin (Site L)) : 0 < spinMass s σ := by
  apply (spinMass_hasSum hs σ).summable.tsum_pos (closed_nonneg hs σ) ⟨0,Fin.elim0⟩
  simp [closedWeight, run, word, prior, wordWeight, vacuum]
  exact Real.exp_pos _

theorem spinMass_reverse (s : ℝ) (σ : Spin (Site L)) :
    spinMass s (reverseSpin _ σ) = spinMass s σ := by
  simp [spinMass, closedWeight, reverse_paint]

theorem fieldZ_spin {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    fieldZ L s h = ∑ σ : Spin (Site L), spinMass s σ * Real.exp (h * mag σ) := by
  apply (seamSum_hasSum hs (longitudinal (Site L) h) 0).unique
  have he := hasSum_sum (s := Finset.univ) (fun σ _ =>
    (spinMass_hasSum hs (σ : Spin (Site L))).mul_right (Real.exp (h * mag σ)))
  convert he using 1
  funext ω
  unfold seamMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hh : paint (run bond ω) σ = σ
  · simp [longitudinal, closedWeight, hh]
  · simp [longitudinal, closedWeight, hh, Ne.symm hh]

theorem fieldZ_even {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    fieldZ L s (-h) = fieldZ L s h := by
  rw [fieldZ_spin hs, fieldZ_spin hs, ← Equiv.sum_comp (reverseSpin (Site L))
    (fun σ => spinMass s σ * Real.exp (-h * mag σ))]
  simp [spinMass_reverse]

theorem fieldZ_zero {s : ℝ} (hs : 0 ≤ s) :
    fieldZ L s 0 = normalizer (bond (L := L)) s := by
  have hz := fieldZ_z (L := L) 1 s (by simpa) 0
  rw [zGenerating, Complex.ofReal_zero, field_zero, seamZ_base 1 s (by simpa), one_mul] at hz
  exact Complex.ofReal_injective hz.symm

def spinLaw (s h : ℝ) (σ : Spin (Site L)) :=
  spinMass s σ * Real.exp (h * mag σ) / fieldZ L s h

theorem spinLaw_pos {s : ℝ} (hs : 0 ≤ s) (h : ℝ) (σ : Spin (Site L)) : 0 < spinLaw s h σ :=
  div_pos (mul_pos (spinMass_pos hs _) (Real.exp_pos _)) (fieldZ_positive hs _)

theorem spinLaw_total {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    ∑ σ : Spin (Site L), spinLaw s h σ = 1 := by
  unfold spinLaw
  rw [← Finset.sum_div, ← fieldZ_spin hs h, div_self (fieldZ_positive hs h).ne']

theorem spin_mgf {s : ℝ} (hs : 0 ≤ s) (h k : ℝ) :
    (∑ σ : Spin (Site L), spinLaw s h σ * Real.exp ((k-h) * mag σ)) =
      fieldZ L s k / fieldZ L s h := by
  rw [fieldZ_spin hs k, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  rw [spinLaw, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
  congr 3
  ring

def magMean (L : ℕ) [NeZero L] (s h : ℝ) := ∑ σ : Spin (Site L), spinLaw s h σ * mag σ
def mL (L : ℕ) [NeZero L] (s h : ℝ) := magMean L s h / (L:ℝ)^3

theorem magMean_zero (s : ℝ) : magMean L s 0 = 0 := by
  have h := Equiv.sum_comp (reverseSpin (Site L)) (fun σ => spinLaw s 0 σ * mag σ)
  simp [spinLaw, spinMass_reverse] at h
  unfold magMean
  simp only [spinLaw, zero_mul, Real.exp_zero, mul_one]
  linarith

theorem magMean_bound {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    |magMean L s h| ≤ (L:ℝ)^3 / 2 := by
  unfold magMean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ σ : Spin (Site L), spinLaw s h σ * ((L:ℝ)^3 / 2) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_of_pos (spinLaw_pos hs h σ)]
      apply mul_le_mul_of_nonneg_left _ (spinLaw_pos hs h σ).le
      simpa only [volume, Nat.cast_pow] using mag_bound σ
    _ = _ := by rw [← Finset.sum_mul, spinLaw_total hs, one_mul]

end Dyson.Core
