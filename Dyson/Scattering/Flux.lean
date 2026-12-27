module
public import Dyson.Scattering.Recurrence

/-! Summation by parts for the cubic recurrence.  A crude comparison alone
proves finiteness of the Watson integral.  Sharper rational functions will
be used for numerical enclosures. -/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace Dyson.Cubic

def flux (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  36*(n+1:ℝ)^3*w n*u (n+1) - back (n+1)*w (n+1)*u n

def adjoint (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  36*r^3*w (r-1) - diag r*w r + back (r+1)*w (r+1)

theorem flux_sub (w : ℝ → ℝ) (n : ℕ) :
    flux w n - flux w (n+1) = adjoint w (n+1) * u (n+1) := by
  unfold flux adjoint
  push_cast
  rw [add_sub_cancel_right, show (n:ℝ)+1+1 = n+2 by ring]
  linear_combination -w (n+1) * u_recurrence n

theorem back_bounds (n : ℕ) : 0 ≤ back (n+1) ∧ back (n+1) ≤ 4*(n+1:ℝ)^3 := by
  unfold back
  constructor
  · have : 0 ≤ 2*((n:ℝ)+1) - 1 := by linarith
    positivity
  · linarith

theorem u_ratio (n : ℕ) : u n ≤ 6 * u (n+1) := by
  induction n with
  | zero => norm_num [u_zero, u_one]
  | succ n ih =>
    have h : 0 ≤ diag (n+1) - 6*back (n+1) - 6*(n+2:ℝ)^3 := by
      unfold diag back
      ring_nf
      positivity
    apply le_of_mul_le_mul_left _ (show 0 < 6*(n+2:ℝ)^3 by positivity)
    linarith only [mul_nonneg h (u_nonneg (n+1)),
      mul_le_mul_of_nonneg_left ih (back_bounds n).1, u_recurrence n]

def rough (r : ℝ) := 1/(r+1)^2

theorem rough_flux_nonneg (n : ℕ) : 0 ≤ flux rough n := by
  have p := u_nonneg (n+1)
  have h : back (n+1)*rough (n+1)*u n ≤
      4*(n+1:ℝ)^3*rough n*(6*u (n+1)) := by
    have : rough (n+1) ≤ rough n := by
      unfold rough; gcongr; linarith
    have := u_nonneg n
    have : 0 ≤ rough (n+1) := by unfold rough; positivity
    have : 0 ≤ rough n := by unfold rough; positivity
    gcongr
    · exact (back_bounds n).2
    · exact u_ratio n
  unfold flux
  have : 0 ≤ rough n := by unfold rough; positivity
  linarith only [h, show 0 ≤ ((n:ℝ)+1)^3*rough n*u (n+1) by positivity]

theorem rough_adjoint (n : ℕ) : 1 ≤ adjoint rough (n+1) := by
  unfold adjoint rough diag back
  rw [add_sub_cancel_right]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem rough_partial (n : ℕ) : ∑ i ∈ range n, u (i+1) ≤ 6 := by
  calc
    _ ≤ ∑ i ∈ range n, (flux rough i - flux rough (i+1)) := by
        apply sum_le_sum; intro i _
        rw [flux_sub]
        exact le_mul_of_one_le_left (u_nonneg _) (rough_adjoint _)
    _ ≤ 6 := by
        rw [sum_range_sub']
        have h0 : flux rough 0 ≤ 6 := by norm_num [flux, rough, back, u_zero, u_one]
        linarith only [rough_flux_nonneg n, h0]

theorem u_summable : Summable u :=
  (summable_nat_add_iff 1).mp (summable_of_sum_range_le (fun _ => u_nonneg _) rough_partial)

theorem u_tail_le : (∑' n, u (n+1)) ≤ 6 :=
  ((summable_nat_add_iff 1).mpr u_summable).tsum_le_of_sum_range_le rough_partial

theorem u_rate : Tendsto (fun n : ℕ => ((n:ℝ)+1)*u n) atTop (𝓝 0) := by
  have h := u_summable.tendsto_sum_tsum_nat
  have h' := (h.sub (h.comp (Nat.tendsto_div_const_atTop (n:=2)
    (by decide)))).const_mul 2
  rw [sub_self, mul_zero] at h'
  have h'' := h'.add u_summable.tendsto_atTop_zero
  rw [zero_add] at h''
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h''
    (fun n => mul_nonneg (by positivity) (u_nonneg n)) ?_
  intro n
  change ((n:ℝ)+1)*u n ≤ 2*((∑ i ∈ range n, u i) - ∑ i ∈ range (n/2), u i) + u n
  have hn : n / 2 ≤ n := by omega
  have he := sum_range_add_sum_Ico u hn
  have hv : ∑ _ ∈ Ico (n/2) n, u n ≤ ∑ i ∈ Ico (n/2) n, u i :=
    sum_le_sum fun _ hi => u_anti (mem_Ico.mp hi).2.le
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico] at hv
  have hw : (n:ℝ) ≤ 2*↑(n - n/2) := by exact_mod_cast (show n ≤ 2*(n - n/2) by omega)
  linarith only [he, hv, mul_le_mul_of_nonneg_right hw (u_nonneg n)]

end Dyson.Cubic
