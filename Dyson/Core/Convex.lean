module
public import Dyson.Core.SpinLaw

/-! Convexity, field derivative and physical normalization in finite
volume. The supporting line is obtained by reweighting the interacting
spin measure. -/

@[expose] public section
noncomputable section
namespace Dyson.Core
open Filter Topology

variable {L : ℕ} [NeZero L] {s : ℝ}

theorem volume_pos (L : ℕ) [NeZero L] : 0 < (L:ℝ)^3 :=
  pow_pos (by exact_mod_cast NeZero.pos L) _

theorem fieldZ_deriv (hs : 0 ≤ s) (h : ℝ) :
    HasDerivAt (fieldZ L s) (fieldZ L s h * magMean L s h) h := by
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ =>
    (((hasDerivAt_id' h).mul_const (mag (σ : Spin (Site L)))).exp).const_mul (spinMass s σ))
  convert he using 1
  · exact funext (fieldZ_spin hs)
  · rw [magMean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [spinLaw, ← mul_assoc, mul_div_cancel₀ _ (fieldZ_positive hs h).ne']
    ring

theorem phiL_log (L : ℕ) [NeZero L] (hs : 0 ≤ s) :
    phiL L s = fun h => (Real.log (fieldZ L s h) - Real.log (fieldZ L s 0)) / (L:ℝ)^3 := by
  funext h
  rw [phiL_field L hs, Real.log_div (fieldZ_positive hs _).ne' (fieldZ_positive hs _).ne']

theorem phiL_deriv (hs : 0 ≤ s) (h : ℝ) : HasDerivAt (phiL L s) (mL L s h) h := by
  rw [phiL_log L hs]
  have he := (fieldZ_deriv (L := L) hs h).log (fieldZ_positive hs h).ne'
  rw [mul_div_cancel_left₀ _ (fieldZ_positive hs h).ne'] at he
  exact (he.sub_const _).div_const _

theorem phiL_even (hs : 0 ≤ s) (h : ℝ) : phiL L s (-h) = phiL L s h := by
  simp only [phiL_log L hs, fieldZ_even hs h]

@[simp] theorem phiL_zero (L : ℕ) [NeZero L] (s : ℝ) : phiL L s 0 = 0 := sub_self _

theorem phiL_mgf (hs : 0 ≤ s) (h k : ℝ) :
    (∑ σ : Spin (Site L), spinLaw s h σ * Real.exp ((k-h) * mag σ)) =
      Real.exp ((phiL L s k - phiL L s h) * (L:ℝ)^3) := by
  rw [spin_mgf hs, phiL_log L hs]
  rw [← sub_div, div_mul_cancel₀ _ (volume_pos L).ne', sub_sub_sub_cancel_right,
    Real.exp_sub, Real.exp_log (fieldZ_positive hs _), Real.exp_log (fieldZ_positive hs _)]

theorem supporting (hs : 0 ≤ s) (h k : ℝ) :
    phiL L s h + (k-h) * mL L s h ≤ phiL L s k := by
  have hj := convexOn_exp.map_sum_le (w := fun σ : Spin (Site L) => spinLaw s h σ)
    (p := fun σ => (k-h) * mag σ) (fun σ _ => (spinLaw_pos hs h σ).le)
    (spinLaw_total hs h) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, phiL_mgf hs h k, Real.exp_le_exp] at hj
  have he : (k-h)*magMean L s h ≤ (phiL L s k - phiL L s h) * (L:ℝ)^3 := by
    rw [magMean, Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum (fun i _ => le_of_eq (mul_left_comm _ _ _))) hj
  rw [mL, ← mul_div_assoc]
  exact add_le_of_le_sub_left ((div_le_iff₀ (volume_pos L)).mpr he)

theorem mL_bound (hs : 0 ≤ s) (h : ℝ) : |mL L s h| ≤ 1/2 := by
  rw [mL, abs_div, abs_of_pos (volume_pos L), div_le_iff₀ (volume_pos L)]
  exact (magMean_bound hs h).trans_eq (by ring)

theorem mL_zero (L : ℕ) [NeZero L] (s : ℝ) : mL L s 0 = 0 := by
  rw [mL, magMean_zero, zero_div]

theorem mL_mono (L : ℕ) [NeZero L] (hs : 0 ≤ s) : Monotone (mL L s) := by
  intro h k hhk
  rcases hhk.eq_or_lt with he | hlt
  · rw [he]
  have h₁ := supporting (L := L) hs h k
  have h₂ := supporting (L := L) hs k h
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hlt)

theorem phiL_range (hs : 0 ≤ s) (h : ℝ) : 0 ≤ phiL L s h ∧ phiL L s h ≤ |h|/2 := by
  constructor
  · simpa only [phiL_zero, mL_zero, mul_zero, add_zero] using supporting (L := L) hs 0 h
  · have he := supporting (L := L) hs h 0
    rw [phiL_zero] at he
    have hb : h*mL L s h ≤ |h| * (1/2) := (le_abs_self (h*mL L s h)).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mL_bound hs h) (abs_nonneg h))
    linarith

theorem phiL_convex (L : ℕ) [NeZero L] (hs : 0 ≤ s) : ConvexOn ℝ Set.univ (phiL L s) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let u := a*x+b*y
  have hx := mul_le_mul_of_nonneg_left (supporting (L := L) hs u x) ha
  have hy := mul_le_mul_of_nonneg_left (supporting (L := L) hs u y) hb
  calc
    _ = a*(phiL L s u+(x-u)*mL L s u)+b*(phiL L s u+(y-u)*mL L s u) := by
      change phiL L s u = _
      have he : a*(x-u)+b*(y-u) = 0 := by
        calc
          _ = a*x+b*y - (a+b)*u := by ring
          _ = 0 := by rw [hab,one_mul]; exact sub_self u
      linear_combination -phiL L s u * hab - mL L s u * he
    _ ≤ _ := add_le_add hx hy

theorem phi_convex (hs : 0 ≤ s) : ConvexOn ℝ Set.univ (phi s) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto (phi_limit s _)
    (((phi_limit s x).const_mul a).add ((phi_limit s y).const_mul b))
    (Eventually.of_forall (fun n => (phiL_convex (side n) hs).2 hx hy ha hb hab))

theorem phi_range (hs : 0 ≤ s) (h : ℝ) : 0 ≤ phi s h ∧ phi s h ≤ |h|/2 :=
  ⟨ge_of_tendsto (phi_limit s h) (Eventually.of_forall fun _ => (phiL_range hs _).1),
    le_of_tendsto (phi_limit s h) (Eventually.of_forall fun _ => (phiL_range hs _).2)⟩

theorem phi_even (hs : 0 ≤ s) (h : ℝ) : phi s (-h) = phi s h := by
  apply tendsto_nhds_unique (phi_limit s (-h))
  simp_rw [phiL_even hs]
  exact phi_limit s h

end Dyson.Core
