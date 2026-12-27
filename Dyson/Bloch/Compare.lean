module
public import Dyson.Bloch.Rough

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

def chargeRate := 1/(4*reroute)

theorem rate_pos : 0 < chargeRate := by
  have := reroute_ge
  exact one_div_pos.mpr (by linarith)

theorem rate_eq : chargeRate*reroute = 1/4 := by
  have h : 0 < reroute := by linarith [reroute_ge]
  rw [chargeRate]; field_simp

theorem rate_le : chargeRate ≤ 1/4 := by
  linarith [mul_le_mul_of_nonneg_left reroute_ge rate_pos.le,rate_eq]

theorem compare_square (d y : ℝ) :
    d^2 + (chargeRate-1)*(d-y)^2 ≤ 2*chargeRate*d^2 + 4*reroute*y^2 := by
  have h := rate_pos
  have hh : 0 ≤ 2-3*chargeRate := by linarith [rate_le]
  apply le_of_mul_le_mul_left _ h
  nlinarith only [sq_nonneg (chargeRate*d-(1-chargeRate)*y),
    mul_nonneg (mul_nonneg h.le hh) (sq_nonneg y),
    congrArg (· * y^2) rate_eq]

theorem compare_removed (B : Finset (Site L)) (f g : Site L → ℝ) :
    removed B f + (chargeRate-1)*removed B (f-g) ≤
      2*chargeRate*removed B f + 4*reroute*removed B g := by
  unfold removed
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have he : slope (f-g) e = slope f e - slope g e := by simp only [slope,Pi.sub_apply]; ring
  rw [he]
  exact compare_square _ _

def toll (B : Finset (Site L)) (n : ℕ) (f g : Site L → ℝ) :=
  shell B g + 4*reroute*removed B g + fault B n f

theorem toll_pos (B : Finset (Site L)) (n : ℕ) (f g : Site L → ℝ) :
    0 ≤ toll B n f g := by
  have ht : 0 ≤ reroute := zero_le_one.trans reroute_ge
  exact add_nonneg (add_nonneg
      (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg two_pos.le (vol_pos _).le)
        (area_pos (density_pos _ _) _ _))
      (mul_nonneg (by positivity : (0:ℝ) ≤ 4*reroute) (sum_nonneg fun _ _ => sq_nonneg _)))
    (sum_nonneg fun _ _ => mul_nonneg (bad_pos _ _ _ _) (sq_nonneg _))

theorem compare_energy (B : Finset (Site L)) (n : ℕ) (f g : Site L → ℝ)
    (h : strain (raised B f) = strain g + strain (raised B f-g)) :
    strain g + chargeRate * strain (raised B f-g) ≤ dirichlet B f + toll B n f g := by
  have h₁ := compare_removed B (raised B f) g
  have h₂ := mul_le_mul_of_nonneg_left (removed_bound B n f g)
    (mul_nonneg two_pos.le rate_pos.le)
  have h₃ := dirichlet_pos B (raised B f - g)
  have h₄ : 0 ≤ shell B g := sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg two_pos.le (vol_pos _).le) (area_pos (density_pos _ _) _ _)
  have h₅ : 0 ≤ fault B n f := sum_nonneg fun _ _ =>
    mul_nonneg (bad_pos _ _ _ _) (sq_nonneg _)
  have h₆ := split_energy B (raised B f)
  have h₇ := split_energy B (raised B f-g)
  rw [open_raise] at h₆
  unfold toll
  linarith only [h,h₁,h₂,h₃,h₄,h₅,h₆,h₇,congrArg (chargeRate * ·) h₇,
    mul_le_mul_of_nonneg_right rate_le h₃,mul_le_mul_of_nonneg_right rate_le h₄,
    mul_le_mul_of_nonneg_right rate_le h₅,
    congrArg (· * dirichlet B (raised B f - g)) rate_eq]

theorem missing_size (B : Finset (Site L)) : ((missing B).card:ℝ) ≤ 6 * B.card := by
  let g : Site L → ℝ := fun i => if i ∈ B then 1 else 0
  have hg : ∑ i, g i = (B.card:ℝ) := by simp [g]
  have he : ∑ e : Edge L, (g e.1 + g (tip e)) = 6 * B.card := by
    rw [sum_add_distrib,sum_first,sum_tip,hg]; ring
  rw [← he,missing,← sum_boole]
  refine sum_le_sum fun e _ => ?_
  by_cases ha : e.1 ∈ B <;> by_cases hb : tip e ∈ B <;> simp [g,ha,hb]

end Dyson.Bloch
