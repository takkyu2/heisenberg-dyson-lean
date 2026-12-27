module
public import Dyson.Core.Pass.Overlap

/-! Absorb local gradient costs into one quarter of a time interval
of energy. The smoothing norm is used quadratically throughout. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network Real

theorem cost_square (k : ℕ) (b : ℝ) :
    costAt k b ^ 2 ≤ (276:ℝ)^2 * vol 200 ^ 2 * (k^2*b^2 + 1/k) := by
  rw [costAt,mul_pow,mul_right_comm _ (vol 200 ^ 2),mul_comm _ (vol 200 ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he : ((1:ℝ)/√k)^2 = 1/k := by rw [div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [← he,show (272:ℝ)/√k = 272*(1/√k) by ring]
  nlinarith [sq_nonneg (272*k*b-3*(1/√k)),sq_nonneg (k*b:ℝ),sq_nonneg (1/√k)]

theorem trade {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : x^2 ≤ a*b) :
    x ≤ 2*a + b/8 := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (2*a-b/8)]

theorem smooth_trade {x A D U : ℝ} {k : ℕ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (K : ℕ) (h : x^2 ≤ traceCoeff * A * D * (k^2*U + K/(k:ℝ))) (hk : 0 < k) :
    x ≤ 2 * (traceCoeff * A * (U + K/(k:ℝ)^3)) + k^2*D/8 := by
  have := traceCoeff_pos
  refine trade (by positivity) (by positivity) (h.trans_eq ?_)
  field_simp

variable {L r n k : ℕ} [NeZero L] {S : Finset (Site L)} {A : ℝ}

theorem Overlap.inner_sq (h : Overlap S r A) (hw : Window L r n)
    (B : Finset (Site L)) (f u : Site L → ℝ) (k : ℕ) :
    (∑ i ∈ S, costAt k (u i) * localRoot B f r i)^2 ≤
      traceCoeff * A * dirichlet B f * (k^2*(∑ i ∈ S, (u i)^2) + S.card / (k:ℝ)) := by
  have hc := sum_le_sum (s := S) (fun i _ => cost_square k (u i))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,sum_const,nsmul_eq_mul] at hc
  have hd := sum_mul_sq_le_sq_mul_sq S (fun i => costAt k (u i)) (localRoot B f r)
  apply hd.trans
  apply (mul_le_mul hc (h.local hw B f) (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans hc)).trans_eq
  unfold traceCoeff
  ring

theorem Overlap.both (h : Overlap S r A) (ha : 0 ≤ A) (hw : Window L r n)
    (B : Finset (Site L)) (f u : Site L → ℝ) (hk : 0 < k) (hr : k ≤ r) :
    (∑ i ∈ S, layers B f r n i) + (∑ i ∈ S, costAt k (u i) * localRoot B f r i) ≤
      4 * traceCoeff * A * ((∑ i ∈ S, (u i)^2) + S.card/(k:ℝ)^3) +
        k^2 * dirichlet B f / 4 := by
  have hp : 0 ≤ ∑ i ∈ S, (u i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hv : (S.card:ℝ)/r ≤ k^2*(∑ i ∈ S, (u i)^2) + S.card/(k:ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hr)).trans
      (le_add_of_nonneg_left (by positivity))
  have hm := h.layer_sq ha hw B f
  have hd := dirichlet_pos B f
  have ht := traceCoeff_pos
  have hs := smooth_trade ha hd hp S.card
    (hm.trans (mul_le_mul_of_nonneg_left hv (by positivity))) hk
  have hu := smooth_trade ha hd hp S.card (h.inner_sq hw B f u k) hk
  linarith

end Dyson.Core.Pass
