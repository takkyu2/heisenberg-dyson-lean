module
public import Dyson.Core.Winding
public import Dyson.Core.Law

/-! Orthogonality of independent fair colours conditional on one word. -/

@[expose] public section
noncomputable section
namespace Dyson.Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def flipAt (i : ι) : Equiv.Perm (ι → Bool) where
  toFun b j := if j = i then !(b j) else b j
  invFun b j := if j = i then !(b j) else b j
  left_inv b := by funext j; by_cases h : j = i <;> simp [h]
  right_inv b := by funext j; by_cases h : j = i <;> simp [h]

@[simp] theorem charge_abs (b : Bool) : |charge b| = 1 := by cases b <;> simp [charge]
@[simp] theorem charge_neg (b : Bool) : charge (!b) = -charge b := by cases b <;> simp [charge]

theorem charge_zero (i : ι) : (∑ b : ι → Bool, charge (b i)) = 0 := by
  have he := Equiv.sum_comp (flipAt i) (fun b => charge (b i))
  simp [flipAt] at he
  linarith

theorem charge_pair (i j : ι) :
    (∑ b : ι → Bool, charge (b i) * charge (b j)) =
      if i = j then (2:ℝ)^Fintype.card ι else 0 := by
  by_cases h : i = j
  · subst j
    have h1 (b : Bool) : charge b * charge b = 1 := by cases b <;> simp [charge]
    simp [h1]
  · rw [ite_eq_right h]
    have he := Equiv.sum_comp (flipAt i) (fun b => charge (b i) * charge (b j))
    simp [flipAt, Ne.symm h] at he
    linarith

theorem signed_zero (f : ι → ℝ) :
    (∑ b : ι → Bool, ∑ i, charge (b i) * f i) = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, charge_zero, zero_mul, Finset.sum_const_zero]

theorem signed_covariance (f g : ι → ℝ) :
    (∑ b : ι → Bool, (∑ i, charge (b i) * f i) * (∑ j, charge (b j) * g j)) =
      (2:ℝ)^Fintype.card ι * ∑ i, f i * g i := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [mul_mul_mul_comm (charge _) (f i), ← Finset.sum_mul, charge_pair]
  simp [ite_mul]

theorem signed_variance (f : ι → ℝ) :
    (∑ b : ι → Bool, (∑ i, charge (b i) * f i)^2) =
      (2:ℝ)^Fintype.card ι * ∑ i, (f i)^2 := by
  simp only [sq, signed_covariance]

variable {α : Type} [Fintype α]

def windingSq (L : ℕ) (a : Lift α) := ∑ c, (winding L a c : ℝ)^2
def lengthSq (a : Lift α) := ∑ c, (length a c : ℝ)^2

theorem spinWind_zero (L : ℕ) (a : Lift α) :
    (∑ b : Cycle a → Bool, spinWind L a b) = 0 := signed_zero _

theorem spinWind_variance (L : ℕ) (a : Lift α) :
    (∑ b : Cycle a → Bool, (spinWind L a b)^2) = count a * windingSq L a :=
  signed_variance _

theorem mag_variance (a : Lift α) :
    (∑ b : Cycle a → Bool, (mag (colour a b))^2) = count a * lengthSq a / 4 := by
  simp_rw [colour_mag, div_pow, ← Finset.sum_div, signed_variance]
  norm_num [count, lengthSq]

variable [DecidableEq α]

theorem periodic_variance {L : ℕ} [NeZero L] {x : α → ZMod L}
    {a : Lift α} (h : Compatible x a) :
    (∑ σ : Spin α, if paint a σ = σ then (current a σ / L)^2 else 0) =
      count a * windingSq L a := by
  rw [colour_sum a (fun σ => (current a σ / L)^2)]
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp_rw [current_winding h, mul_div_cancel_left₀ _ hL]
  exact spinWind_variance _ _

end Dyson.Core
