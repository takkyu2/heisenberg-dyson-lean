module
public import Dyson.Core.Relax.Time

@[expose] public section
noncomputable section
namespace Dyson.Core.Relax
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real Turns
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X P : M α} {f g : α → ℝ} {S : Finset α}
variable {r z a b c u v w t q : ℝ} {m n k l L : ℕ}


theorem heat (h : Relaxing K r a) (hh : Relaxing Kᵀ r a)
    (hr : 0 ≤ r) (hd : r ≤ 1) (ha : 0 ≤ a)
    (hp : Submarkov K) (ht : Submarkov Kᵀ) (l : ℕ) (i j : α) :
    (K^(l+l)) i j ≤ a + exp (-(r/2)*l) := by
  have h1 := h.col hr hd ha hp ht j l
  have h2 := hh.col hr hd ha ht (by rwa [transpose_transpose]) i l
  rw [← Matrix.transpose_pow] at h2
  let u := (K^l).col j
  let v := (K^l)ᵀ.col i
  have he := norm2_pos (v-u)
  rw [norm2,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u v] at he
  rw [pow_add]
  change v ⬝ᵥ u ≤ _
  change u ⬝ᵥ u ≤ _ at h1
  change v ⬝ᵥ v ≤ _ at h2
  linarith

theorem relax_more (h : Drain K z) (hb : ∀ i j, P i j ≤ b) (ha : 0 ≤ b)
    (n : ℕ) (i j : α) : (K^n*P) i j ≤ b*exp ((z-1)*n) := by
  induction n generalizing i with
  | zero => simpa using hb i j
  | succ n ih =>
    rw [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    apply (sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (ih l) (h.clear i l))).trans
    rw [← sum_mul,Nat.cast_succ,mul_add,mul_one,exp_add]
    apply le_trans (mul_le_mul_of_nonneg_right ((h.total i).trans
      (by simpa using add_one_le_exp (z-1) : z ≤ exp (z-1))) (by positivity))
    exact le_of_eq (by ring)

theorem slow_exp (ht : 0 ≤ t) (hv : 0 < v) :
    exp (-(4*(t/v)^2)) ≤ 8*v^3/(t+v)^3 := by
  have he : 1+t/v ≤ 2*exp ((t/v)^2) := by nlinarith [add_one_le_exp ((t/v)^2)]
  have hp : t+v ≤ 2*exp ((t/v)^2)*v := by
    rw [← div_le_iff₀ hv,add_div,div_self hv.ne',add_comm]; exact he
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 3) (exp_pos _).le).trans
  rw [mul_pow,mul_pow,← exp_nat_mul]
  calc
    _ = 8*v^3*exp (-(4*(t/v)^2)+(3:ℕ)*(t/v)^2) := by
      rw [exp_add];ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by push_cast;nlinarith [sq_nonneg (t/v)]))

theorem rate_exp (hz : z ≤ 1) (hv : 0 < v) (ht : 16 ≤ (1-z)*v^2)
    (hn : (n:ℝ)^2 ≤ 4*t) :
    exp ((z-1)*t) ≤ 8*v^3/(n+v)^3 := by
  apply le_trans _ (slow_exp (Nat.cast_nonneg _) hv)
  apply exp_le_exp.mpr
  field_simp
  have hh := mul_le_mul_of_nonneg_right hn
    (mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg v))
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (n:ℝ))]

end Dyson.Core.Relax
