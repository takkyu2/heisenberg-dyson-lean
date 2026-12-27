module
public import Dyson.Bloch.Filter

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Real

def spectralMass (a : Modes L) (t : ℝ) (f : Site L → ℝ) :=
  ∑ k, exp (-t*rate a k) * coeff a f k ^ 2

theorem mass_pos (a : Modes L) (t : ℝ) (f : Site L → ℝ) :
    0 ≤ spectralMass a t f :=
  sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)

variable {t u x : ℝ}

structure Band (t u : ℝ) : Prop where
  time : 0 < t
  cut : 2 ≤ chargeRate * u
  inside : u ≤ t

theorem Band.pos (h : Band t u) : 0 < u := pos_of_mul_pos_right (by linarith [h.cut]) rate_pos.le

theorem Band.cap (h : Band t u) (hx : x ≤ chargeRate*u/2) : 1 + x ≤ t := by
  nlinarith [h.cut,h.inside,h.pos,rate_le]

theorem adjusted_tangent (a : Modes L) (h : Band t u) (hx : x ≤ chargeRate*u/2)
    (k : Site L) :
    exp (-x) * (1+x-t*adjusted a t u k) ≤ exp (-t*rate a k) := by
  rw [adjusted]
  split
  next =>
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-t*rate a k)) (exp_pos (-x)).le
    rw [← exp_add,show -x+(x-t*rate a k) = -t*rate a k by ring] at he
    exact (le_of_eq (by ring)).trans he
  next hk =>
    have he := mul_le_mul_of_nonneg_left (not_le.mp hk).le rate_pos.le
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by linarith [h.cut])).trans (exp_pos _).le

theorem mass_tangent (a : Modes L) (h : Band t u) (hx : x ≤ chargeRate*u/2)
    (f : Site L → ℝ) :
    exp (-x) * ((1+x)*(∑ k, coeff a f k ^ 2) -
      t*(∑ k, adjusted a t u k * coeff a f k ^ 2)) ≤ spectralMass a t f := by
  unfold spectralMass
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (adjusted_tangent a h hx k) (sq_nonneg (coeff a f k)))

theorem unit_tangent (a : Modes L) (h : Band t u) (B : Finset (Site L)) (n : ℕ)
    {f : Site L → ℝ} (hf : sqSum f = 1) (hx : t*effort B f ≤ chargeRate*u/2) :
    exp (-(t*effort B f)) ≤ spectralMass a t (raised B f) +
      t*toll B n f (smooth a t u (raised B f)) := by
  let x := t * effort B f
  have h0 : 0 ≤ x := mul_nonneg h.time.le (effort_pos B f)
  let W := toll B n f (smooth a t u (raised B f))
  have hW : 0 ≤ W := toll_pos _ _ _ _
  have hc : 0 ≤ blocked B f := sum_nonneg fun _ _ => sq_nonneg _
  have he : 1-t*W ≤ (1+x)*(∑ k, coeff a (raised B f) k ^ 2) -
      t*(∑ k, adjusted a t u k * coeff a (raised B f) k ^ 2) := by
    have hn := full_norm a B f
    rw [hf] at hn
    have hh := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 1+x)
    have hm := mul_le_mul_of_nonneg_left (band_le a t u B n f) h.time.le
    have hu := mul_le_mul_of_nonneg_right (h.cap hx) hc
    unfold x effort W at *
    linarith
  have ht := (mul_le_mul_of_nonneg_left he (exp_pos (-x)).le).trans
    (mass_tangent a h hx _)
  have hh := mul_le_of_le_one_left (mul_nonneg h.time.le hW)
    (exp_le_one_iff.mpr (neg_nonpos.mpr h0))
  change exp (-x) ≤ _ + t*W
  linarith

theorem unit_bound (a : Modes L) (h : Band t u) (B : Finset (Site L)) (n : ℕ)
    {f : Site L → ℝ} (hf : sqSum f = 1) :
    exp (-(t*effort B f)) ≤ spectralMass a t (raised B f) +
      t*toll B n f (smooth a t u (raised B f)) + exp (-(chargeRate*u/2)) := by
  rcases le_total (t*effort B f) (chargeRate*u/2) with hx|hx
  · exact (unit_tangent a h B n hf hx).trans (le_add_of_nonneg_right (exp_pos _).le)
  · exact (exp_le_exp.mpr (neg_le_neg hx)).trans
      (le_add_of_nonneg_left (add_nonneg (mass_pos ..) (mul_nonneg h.time.le (toll_pos ..))))

end Dyson.Bloch
