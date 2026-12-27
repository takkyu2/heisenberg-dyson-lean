module
public import Dyson.Core.Mass.Boxes

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}

def short (r n : ℕ) := (n:ℝ) - long r n

theorem short_sq (r n : ℕ) : (short r n)^2 ≤ (r:ℝ) * n := by
  unfold short long
  split
  · simp; positivity
  next h =>
    rw [sub_zero,sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge h)) (by positivity)

def flicker (r : ℕ) (A : Lift α) (b : Cycle A → Bool) :=
  ∑ c, charge (b c) * short r (length A c)

theorem variance (r : ℕ) (A : Lift α) :
    ∑ b, (flicker r A b)^2 ≤ Dyson.Core.count A * (r * (Fintype.card α:ℝ)) := by
  rw [← length_sum A,Nat.cast_sum,Finset.mul_sum]
  unfold flicker Dyson.Core.count
  rw [signed_variance]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => short_sq r (length A c))
    (by positivity)

theorem fraction_long (r : ℕ) (A : Lift (Site L)) (b : Cycle A → Bool) :
    (2*fraction (colour A b)-1)*(L:ℝ)^3 ≤ longLength r A + flicker r A b := by
  rw [fraction,colour_mag]
  have hv : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [show (2 * ((1:ℝ)/2 + ((∑ c, charge (b c)*length A c)/2) / (L:ℝ)^3) - 1) *
      (L:ℝ)^3 = ∑ c, charge (b c)*length A c by field_simp; ring]
  rw [flicker,longLength,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have hl : 0 ≤ long r (length A c) := by unfold long; split <;> positivity
  have hh : charge (b c) ≤ 1 := by unfold charge; split <;> norm_num
  unfold short
  linarith [mul_le_of_le_one_left hl hh]

theorem conditional (hu : 0 < u) (ht : 0 ≤ t) (r k : ℕ) (A : Lift (Site L))
    (hm : longMass r A ≤ 2*t - 1 - u) :
    (∑ b, fraction (colour A b)^k) ≤
      Dyson.Core.count A * (t^k + r / (u^2 * (L:ℝ)^3)) := by
  let V := (L:ℝ)^3
  have hv : 0 < V := volume_pos L
  have he (b : Cycle A → Bool) : fraction (colour A b)^k ≤
      t^k + (flicker r A b)^2 / (u*V)^2 := by
    by_cases h : fraction (colour A b) ≤ t
    · exact (pow_le_pow_left₀ (fraction_bounds _).1 h _).trans (le_add_of_nonneg_right (by positivity))
    have h1 := fraction_long r A b
    rw [longMass,volume,Nat.cast_pow,div_le_iff₀ hv] at hm
    have h2 : u*V ≤ flicker r A b := by
      unfold V at *
      nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge h) hv]
    have h3 := (one_le_div (by positivity : 0 < (u*V)^2)).mpr (pow_le_pow_left₀ (by positivity) h2 2)
    exact (pow_le_one₀ (fraction_bounds _).1 (fraction_bounds _).2).trans
      (h3.trans (le_add_of_nonneg_left (by positivity)))
  refine (sum_le_sum fun b _ => he b).trans ?_
  rw [sum_add_distrib,← sum_div]
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (variance r A) (by positivity))) ?_
  rw [volume]
  simp only [Dyson.Core.count,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold V
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp
  exact le_of_eq (by ring)

theorem fraction_conditional (hs : 0 ≤ s) (hu : 0 < u) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (r k : ℕ) (π : Perm (Site L)) :
    tilt r l π * (∑ σ, both s π σ * fraction σ^k) ≤
      base s π * tilt r l π * (t^k + r / (u^2 * (L:ℝ)^3)) +
      base s π * Real.exp (-l*(2*t-1-u)) := by
  have hb := base_pos hs π
  have hg := tilt_pos r l π
  by_cases hm : longMass r (plain π) ≤ 2*t-1-u
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hb (Real.exp_pos _).le))
    rw [colours s π (fun σ => fraction σ ^ k)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (conditional hu ht r k _ hm)
      (div_nonneg (free_pos L hs _ _) (Z_pos L s).le)) hg.le).trans_eq ?_
    rw [base,weights,factor_eq]
    ring
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hh := (sum_le_sum (s := univ) (fun σ _ => mul_le_of_le_one_right
      (both_pos hs π σ) (pow_le_one₀ (fraction_bounds σ).1 (fraction_bounds σ).2 (n := k))))
    rw [both_row] at hh
    rw [mul_comm (base s π)]
    exact mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_of_not_ge hm) (neg_nonpos.mpr hl))) hh
      (sum_nonneg fun σ _ => mul_nonneg (both_pos hs _ _)
        (pow_nonneg (fraction_bounds _).1 _)) (Real.exp_pos _).le

end Dyson.Core.Mass
