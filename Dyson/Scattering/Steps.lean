module
public import Dyson.Scattering.Integrals

/-! Exact integer checks for the first 256 terms. No division on naturals
or rounded intermediate values occur on the checking side. -/

@[expose] public section
noncomputable section
open Finset

namespace Dyson.Cubic

def Row (n a b p q : ℕ) : Prop :=
  u n = a/(36:ℝ)^n ∧
  u (n+1) = b/(36:ℝ)^(n+1) ∧
  (∑ i ∈ range n, u (i+1)) = p/(36:ℝ)^n ∧
  (∑ i ∈ range n, v i) = q/(36:ℝ)^n

theorem row_zero : Row 0 1 6 0 0 := by norm_num [Row, u_zero, u_one]

theorem row_step {n a b p q c l t : ℕ} (h : Row n a b p q)
    (check : (n+2)^3*c + 36*(n+1)*(2*n+1)*(2*n+3)*a =
        2*(2*n+3)*(10*(n+1)^2+10*(n+1)+3)*b ∧
      l = 36*p+b ∧ (2*n+1)*t = (2*n+1)*36*q + b) :
    Row (n+1) b c l t := by
  obtain ⟨ha,hb,hp,hq⟩ := h
  obtain ⟨hc,hl,ht⟩ := check
  have rc : (n+2:ℝ)^3*c + 36*(n+1:ℝ)*(2*n+1)*(2*n+3)*a =
        2*(2*n+3:ℝ)*(10*(n+1:ℝ)^2+10*(n+1)+3)*b := by exact_mod_cast hc
  have rt : (2*n+1:ℝ)*t = (2*n+1:ℝ)*36*q + b := by exact_mod_cast ht
  refine ⟨hb, ?_, ?_, ?_⟩
  · have hrec := u_recurrence n
    rw [ha, hb, pow_succ (36:ℝ)] at hrec
    rw [pow_succ, pow_succ]
    unfold diag back at hrec
    apply (mul_left_cancel₀ (show 36*(n+2:ℝ)^3 ≠ 0 by positivity))
    rw [hrec]
    field_simp
    linear_combination -rc
  · rw [sum_range_succ, hp, hb, hl, pow_succ]
    push_cast; field_simp
  · rw [sum_range_succ, hq, v, hb, pow_succ]
    field_simp
    linear_combination -rt

end Dyson.Cubic
