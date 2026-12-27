module
public import Dyson.Core.Flight.Pair

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


def fall (b u : ℝ) := b/u^3

def runoff (a b v u : ℝ) := fall a u + fall b (u+v)

def forecast (a b v u : ℝ) := 2*(a/u^2+b/(u+v)^2)
def variance (a b v u : ℝ) := 2*(a/u+b/(u+v))

theorem fall_linear (ha : 0 ≤ a) (hu : 1 ≤ u) :
    u*fall a u ≤ 2*(a/u-a/(u+1)) := by
  have h : 0 < u := by linarith
  unfold fall
  field_simp
  nlinarith

theorem fall_square (ha : 0 ≤ a) (hu : 1 ≤ u) :
    fall a u ≤ 2*(a/u^2-a/(u+1)^2) := by
  have h : 0 < u := by linarith
  unfold fall
  field_simp
  nlinarith [mul_nonneg ha (sub_nonneg.mpr (one_le_pow₀ hu (n:=2)))]

theorem forecast_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (hu : 1 ≤ u) :
    runoff a b v u ≤ forecast a b v u - forecast a b v (u+1) := by
  unfold runoff forecast
  rw [add_right_comm u 1]
  linarith [fall_square ha hu,fall_square hb (show 1 ≤ u+v by linarith)]

theorem variance_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (hu : 1 ≤ u) :
    u * runoff a b v u ≤ variance a b v u - variance a b v (u+1) := by
  unfold runoff variance
  rw [add_right_comm u 1]
  linarith [fall_linear ha hu,fall_linear hb (show 1 ≤ u+v by linarith),
    mul_nonneg hv (show 0 ≤ fall b (u+v) by exact div_nonneg hb (pow_nonneg (by linarith) _))]

theorem square_tendsto : Tendsto (fun n : ℕ => n^2) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : 2 ≠ 0) n) tendsto_id

theorem shell {F : ℕ → ℝ} (hs : HasSum F r) {m : ℕ} (A : ℕ → ℝ)
    (hp : ∀ n, m ≤ n → 0 ≤ A n)
    (h : ∀ n, m ≤ n → ∃ d, 0 ≤ d ∧ (2*(n:ℝ)+1)*d ≤ A n - A (n+1) ∧
      ∀ j, n^2 ≤ j → j < (n+1)^2 → |F j| ≤ d) :
    |r - ∑ j ∈ range (m^2), F j| ≤ A m := by
  have hb (n : ℕ) (hn : m ≤ n) :
      |(∑ j ∈ range (n^2), F j) - ∑ j ∈ range (m^2), F j| ≤ A m - A n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨d,hd,hd',hf⟩ := h n hn
      rw [show (n+1)^2=n^2+(2*n+1) by ring,sum_range_add,add_sub_right_comm]
      apply (abs_add_le _ _).trans
      have he := abs_sum_le_sum_abs (fun j => F (n^2+j)) (range (2*n+1))
      have hk := he.trans (sum_le_sum fun j hj => hf (n^2+j) (by omega)
        (by rw [show (n+1)^2=n^2+(2*n+1) by ring]; exact Nat.add_lt_add_left (mem_range.mp hj) _))
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one] at hk
      linarith
  apply le_of_tendsto (((hs.tendsto_sum_nat.comp square_tendsto).sub_const
    (∑ j ∈ range (m^2), F j)).abs)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (hb n hn).trans (sub_le_self _ (hp n hn))

end Dyson.Core.Flight
