module
public import Dyson.Bloch.Fibres

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

theorem heat_diag (a : Modes L) (t : ℝ) (x : Site L) :
    ∑ k, Real.exp (-t*rate a k)*(a.F k x)^2 = torHeat L t := by
  rw [← kernel_diag t x,a.heat,synth_entry]
  exact sum_congr rfl fun k _ => by rw [rate,sq,mul_assoc]

theorem torHeat_pos (L : ℕ) [NeZero L] (t : ℝ) : 0 ≤ torHeat L t := by
  rw [← heat_diag (modes_exist L).some t 0]
  exact sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem kernel_le (a : Modes L) (t : ℝ) (x y : Site L) :
    ∑ k, Real.exp (-t*rate a k)*(a.F k x*a.F k y) ≤ torHeat L t := by
  have h (k) : 2*(Real.exp (-t*rate a k)*(a.F k x*a.F k y)) ≤
      Real.exp (-t*rate a k)*(a.F k x)^2 + Real.exp (-t*rate a k)*(a.F k y)^2 := by
    nlinarith [mul_nonneg (Real.exp_pos (-t*rate a k)).le (sq_nonneg (a.F k x-a.F k y))]
  have hh := sum_le_sum (s := univ) fun k _ => h k
  rw [← Finset.mul_sum,sum_add_distrib,heat_diag,heat_diag] at hh
  exact le_of_mul_le_mul_left (hh.trans_eq (two_mul _).symm) two_pos

theorem sum_mass (a : Modes L) (t : ℝ) (B : Finset (Site L)) {U : RM (Site L)}
    (h : Ortho U) :
    ∑ i, spectralMass a t (raised B (U i)) ≤
      ((L:ℝ)^3 + 2 * vol 120 * B.card)*torHeat L t := by
  unfold spectralMass coeff raised
  simp only [Function.comp_apply]
  rw [sum_comm]
  simp only [← Finset.mul_sum,collision h]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (collision_count B) (torHeat_pos _ _))
  rw [Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  rw [show ((fibre B x).card:ℝ)*torHeat L t =
      ∑ y, if fill B y = fill B x then torHeat L t else 0 by
        rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl]
  refine sum_le_sum fun y _ => ?_
  by_cases he : fill B y = fill B x
  · simp only [ite_eq_left he]; exact kernel_le a t x y
  · simp [he]

theorem sum_fault (B : Finset (Site L)) (n : ℕ) {U : RM (Site L)} (h : Ortho U) :
    ∑ i, fault B n (U i) ≤ 12 * ∑ j, bad B j 200 n := by
  unfold fault
  rw [sum_comm]
  have he (e : Edge L) : ∑ i, slope (raised B (U i)) e ^ 2 ≤ 4 := by
    apply le_trans (b := ∑ i, (2*(U i (fill B e.1))^2 + 2*(U i (fill B (tip e)))^2))
    · refine sum_le_sum fun i _ => ?_
      simp only [slope,raised,Function.comp_apply]
      nlinarith [sq_nonneg (U i (fill B e.1) + U i (fill B (tip e)))]
    · rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      simp [sq,h.cols]; norm_num
  apply le_trans (b := ∑ e : Edge L, bad B e.1 200 n * 4)
  · refine sum_le_sum fun e _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (he e) (bad_pos _ _ _ _)
  · rw [← Finset.sum_mul,sum_first (fun i => bad B i 200 n)]; linarith

end Dyson.Bloch
