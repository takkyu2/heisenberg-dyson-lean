module
public import Dyson.Core.Seam

/-! Longitudinal and transverse responses. All derivatives here are
taken in the real twist angle θ with a phase ±θ/L per oriented step.
The argument c of Rz and Ry corresponds to the field h=c/V. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

def curvature (F : ℝ → ℂ) : ℝ := (-iteratedDeriv 2 F 0 / F 0).re

def response (L : ℕ) (β : ℝ) (F : ℝ → ℂ) := curvature F / (β*L)

variable (L : ℕ) [NeZero L]

def Rz (β t c : ℝ) := response L β (zGenerating L β t (c / (L:ℝ)^3))
def Ry (β t c : ℝ) := response L β (yGenerating L β t (c / (L:ℝ)^3))
def A (β t : ℝ) := meanWinding L (β*t) / (β*L)

theorem Rz_formula (β t : ℝ) (hs : 0 ≤ β*t) (c : ℝ) :
    Rz L β t c =
      seamSum (β*t) (longitudinal (Site L) (c/(L:ℝ)^3)) 2 /
        fieldZ L (β*t) (c/(L:ℝ)^3) / (β*L) := by
  have h := seamSum_second β t hs (longitudinal (Site L) (c/(L:ℝ)^3))
  rw [complexify_z] at h
  rw [Rz, response, curvature, fieldZ_z β t hs, zGenerating, h, ← Complex.ofReal_div,
    Complex.ofReal_re]

theorem Ry_formula (β t : ℝ) (hs : 0 ≤ β*t) (c : ℝ) :
    Ry L β t c =
      seamSum (β*t) (transverse (Site L) (c/(L:ℝ)^3)) 2 /
        fieldZ L (β*t) (c/(L:ℝ)^3) / (β*L) := by
  have h := seamSum_second β t hs (transverse (Site L) (c/(L:ℝ)^3))
  rw [complexify_y] at h
  rw [Ry, response, curvature, fieldZ_y β t hs, yGenerating_eq, h, ← Complex.ofReal_div,
    Complex.ofReal_re]

theorem Rz_nonneg {β t : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) (c : ℝ) : 0 ≤ Rz L β t c := by
  have hs := mul_nonneg hb ht
  rw [Rz_formula L β t hs c]
  exact div_nonneg (div_nonneg (tsum_nonneg
    (seamMoment_nonneg hs (longitudinal_nonneg _) 1)) (fieldZ_positive hs _).le)
    (by positivity)

theorem Ry_nonneg {β t c : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    0 ≤ Ry L β t c := by
  have hs := mul_nonneg hb ht
  rw [Ry_formula L β t hs c]
  exact div_nonneg (div_nonneg (tsum_nonneg
    (seamMoment_nonneg hs (transverse_nonneg (by positivity)) 1)) (fieldZ_positive hs _).le)
    (by positivity)

theorem Rz_zero (hL : 3 ≤ L) (β t : ℝ) (hs : 0 ≤ β*t) : Rz L β t 0 = A L β t := by
  rw [Rz, response, curvature, zero_div, zGenerating, Complex.ofReal_zero, field_zero,
    winding_curvature hL β t hs, Complex.ofReal_re, A]

theorem Ry_zero (hL : 3 ≤ L) (β t : ℝ) (hs : 0 ≤ β*t) : Ry L β t 0 = A L β t := by
  rw [← Rz_zero L hL β t hs, Ry, Rz, zero_div, generating_zero_field]

theorem A_nonneg (hL : 3 ≤ L) {β t : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ t) :
    0 ≤ A L β t := by
  rw [← Rz_zero L hL β t (mul_nonneg hb ht)]
  exact Rz_nonneg L hb ht 0

theorem A_expectation (hL : 3 ≤ L) (β t : ℝ) (hb : 0 < β) (ht : 0 ≤ t) :
    HasSum (fun ω : History (Edge L) =>
      law bond (β*t) ω * ∑ c, ((winding L (run bond ω) c : ℝ) / Real.sqrt (β*L))^2)
      (A L β t) := by
  have he := (winding_expectation hL (β*t) (mul_nonneg hb.le ht)).div_const (β*L)
  convert he using 1 <;> try rfl
  funext ω
  simp only [div_pow, Real.sq_sqrt (show 0 ≤ β*(L:ℝ) by positivity), ← Finset.sum_div,
    windingSq, mul_div_assoc]

end Dyson.Core
