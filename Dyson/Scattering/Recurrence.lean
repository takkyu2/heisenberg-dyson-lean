module
public import Dyson.Scattering.Parts

/-! Eliminate the three mixed moments. The resulting recurrence includes
the exact normalization (six choices per step) for the simple cubic walk. -/

@[expose] public section
noncomputable section
open Real

namespace Dyson.Cubic

theorem B_step (n : ℕ) :
    (n + 2 : ℝ) * B (n+1) = (n + 1) * (A n + 2*C n) := by
  have h := parts (n+1) (fun _ => 1) continuous_const
  simp only [Nat.cast_add, Nat.cast_one, mul_one, Nat.add_sub_cancel, sub_mul, one_mul] at h
  rw [mean_sub (by fun_prop) (by fun_prop)] at h
  unfold A B
  have h' := split_B n
  unfold B at h'
  linear_combination h + (n+1:ℝ) * h'

theorem C_step (n : ℕ) :
    (n + 3 : ℝ) * C (n+1) = (n + 1) * (2*B n + T n) := by
  have h := parts (n+1) (fun y => cos y.1) (by fun_prop)
  change C (n+1) = (↑(n+1:ℕ) : ℝ) *
    mean (fun k => (Y k - X k ^ 2 * Y k) * S k ^ n) at h
  simp only [Nat.cast_add, Nat.cast_one, sub_mul] at h
  rw [mean_sub (by fun_prop) (by fun_prop), mean_Y] at h
  linear_combination 2*h + (n+1:ℝ) * split_C n

theorem T_step (n : ℕ) :
    (n + 4 : ℝ) * T (n+1) = 3*(n + 1) * C n := by
  have h := parts (n+1) (fun y => cos y.1 * cos y.2) (by fun_prop)
  change T (n+1) = (↑(n+1:ℕ) : ℝ) *
    mean (fun k => (Y k*Z k - X k ^ 2 * (Y k*Z k)) * S k ^ n) at h
  simp only [Nat.cast_add, Nat.cast_one, sub_mul] at h
  rw [mean_sub (by fun_prop) (by fun_prop), mean_YZ] at h
  linear_combination 3*h + (n+1:ℝ) * split_T n

theorem A_step (n : ℕ) :
    (n + 2 : ℝ) * A (n+2) = 3*(n + 1) * (A n + 2*C n) := by
  rw [A_succ (n+1)]
  linear_combination 3 * B_step n

theorem A_two : A 2 = 3/2 := by
  have h := A_step 0
  norm_num [A_zero, C_zero] at h
  linarith

theorem odd_vanish (n : ℕ) : A (2*n+1) = 0 ∧ C (2*n+1) = 0 := by
  have h : ∀ m : ℕ, B (2*m) = 0 ∧ T (2*m) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨B_zero, T_zero⟩
    | succ m ih =>
      have a := A_succ (2*m)
      rw [ih.1, mul_zero] at a
      have c := C_step (2*m)
      rw [ih.1, ih.2, mul_zero, add_zero, mul_zero] at c
      have c' := (mul_eq_zero.mp c).resolve_left (by positivity)
      rw [Nat.mul_succ]
      have b := B_step (2*m+1)
      have t := T_step (2*m+1)
      rw [a, c', mul_zero, add_zero, mul_zero] at b
      rw [c', mul_zero] at t
      exact ⟨(mul_eq_zero.mp b).resolve_left (by positivity),
        (mul_eq_zero.mp t).resolve_left (by positivity)⟩
  rw [A_succ, (h n).1, mul_zero]
  have c := C_step (2*n)
  rw [(h n).1, (h n).2, mul_zero, add_zero, mul_zero] at c
  exact ⟨rfl, (mul_eq_zero.mp c).resolve_left (by positivity)⟩

theorem A_recurrence (n : ℕ) :
    (n+4:ℝ)^3 * A (n+4) =
    (n+3:ℝ) * (10*(n:ℝ)^2+60*n+92) * A (n+2) -
      9*(n+1:ℝ)*(n+2)*(n+3)*A n := by
  have h₁ := A_step (n+2)
  have h₂ := C_step (n+1)
  have h₃ := T_step n
  have h₄ := A_step n
  have h₅ := A_succ (n+1)
  push_cast at h₁ h₂
  linear_combination (n+4:ℝ)^2 * h₁ + 6*(n+3:ℝ)*(n+4) * h₂
    + 6*(n+3:ℝ)*(n+2)*h₃ - 3*(n+3:ℝ)*(n+2)*h₄
    - 4*(n+3:ℝ)*(n+4)*(n+2)*h₅

def u (n : ℕ) : ℝ := mean fun k => symbol k ^ (2*n)

theorem u_eq (n : ℕ) : u n = A (2*n) / 3^(2*n) := by
  simp only [u, A, symbol, div_pow, mean]
  simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
  ring

theorem u_zero : u 0 = 1 := by simp [u_eq, A_zero]
theorem u_one : u 1 = 1/6 := by norm_num [u_eq, A_two]

def diag (r : ℝ) := 2*(2*r+1)*(10*r^2+10*r+3)
def back (r : ℝ) := r*(2*r-1)*(2*r+1)

theorem u_recurrence (n : ℕ) :
    36*(n+2:ℝ)^3 * u (n+2) =
      diag (n+1) * u (n+1) - back (n+1) * u n := by
  have h := A_recurrence (2*n)
  push_cast at h
  unfold diag back
  rw [u_eq, u_eq, u_eq, Nat.mul_add, Nat.mul_add, pow_add, pow_add]
  field_simp
  linear_combination 81/2 * h

theorem u_nonneg (n : ℕ) : 0 ≤ u n := by
  unfold u mean
  exact div_nonneg (MeasureTheory.integral_nonneg fun k => by
    rw [pow_mul]; positivity) (by positivity)

theorem u_anti : Antitone u := by
  apply antitone_nat_of_succ_le
  intro n
  unfold u mean
  refine div_le_div_of_nonneg_right (MeasureTheory.integral_mono
    (intCube (by fun_prop)) (intCube (by fun_prop)) ?_) (by positivity)
  intro k
  simp only [Nat.mul_succ, pow_add, pow_mul]
  have h : symbol k ^ 2 ≤ 1 := by
    have hu := abs_le.mp (symbol_le k)
    nlinarith [hu.1, hu.2]
  exact mul_le_of_le_one_right (by positivity) h

end Dyson.Cubic
