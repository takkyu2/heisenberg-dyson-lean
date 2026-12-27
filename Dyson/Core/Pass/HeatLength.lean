module
public import Dyson.Core.Pass.Nash

/-! Every quadrupling of the time permits doubling the smoothing
length. The finite-time loss and two exception terms are kept. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Dyson.Core.Geometry Network

def heatBound (k t : ℕ) (e d : ℝ) :=
  16*massCoeff/(k:ℝ)^3 + d + 16*e/t

theorem heat_next {k t : ℕ} {x y p e d : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hp : 0 < p) (he : 0 ≤ e) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hb : 32*smoothCoeff*k^2 ≤ p*t) (ha : x ≤ heatBound k t e d)
    (hy : p*t*y ≤ p*t*(massCoeff/(k:ℝ)^3) + smoothCoeff*k^2*(x+d) + 2*p*e) :
    y ≤ heatBound (2*k) (4*t) e d := by
  have hh : y ≤ massCoeff/(k:ℝ)^3 + (x+d)/32 + 2*e/t := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < p*t by positivity)
    have ht' : p*t*(2*e/t) = 2*p*e := by field_simp
    linarith [mul_le_mul_of_nonneg_right hb (add_nonneg hx hd)]
  unfold heatBound at *
  push_cast
  have hp' := div_nonneg mass_pos.le (show 0 ≤ (k:ℝ)^3 by positivity)
  have he' := div_nonneg he (Nat.cast_nonneg (α := ℝ) t)
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev] at hp' he' hh ha ⊢
  linarith

namespace Track
variable {L : ℕ} [NeZero L] {r n N t k m U : ℕ} {p : ℝ} {x : Site L} {a : Track L}

theorem Valid.double_length (h : a.Valid p N) (hp : 0 < p) (hw : Window L r n)
    (hx : x ∉ a.state 0) (ht : 4*t ≤ N) (ht' : 0 < t) (hk : k ≤ r) (hk' : 0 < k)
    (hb : 32*smoothCoeff*k^2 ≤ p*t)
    (ha : norm2 (a.spread x t) ≤ heatBound k t (a.errors r n N x) (a.loss N)) :
    norm2 (a.spread x (4*t)) ≤ heatBound (2*k) (4*t) (a.errors r n N x) (a.loss N) := by
  apply (h.shrink x (show t+t ≤ 4*t by omega) ht).trans
  exact heat_next hk' ht' hp (h.errors_pos hx) h.loss_pos (norm2_pos _) hb ha
    (h.phase hp.le hw hx (by omega) hk hk')

theorem Valid.diffuse (h : a.Valid p N) (hp : 0 < p) (hw : Window L r n)
    (hx : x ∉ a.state 0) (hu : 0 < U) (hb : 32*smoothCoeff ≤ p*U)
    (hk : 2^m ≤ r) (ht : U*(2^m)^2 ≤ N) :
    norm2 (a.spread x (U*(2^m)^2)) ≤
      heatBound (2^m) (U*(2^m)^2) (a.errors r n N x) (a.loss N) := by
  induction m with
  | zero =>
    have hh := (h.packet ht hx).norm
    have hm : 1 ≤ 16 * massCoeff := by norm_num [massCoeff,vol]
    have he := h.errors_pos (r := r) (n := n) hx
    rw [norm2_eq,heatBound]
    have hd := h.loss_pos
    have hw' := l2_pos univ (a.spread x (U*(2^0)^2))
    have hs : l2 univ (a.spread x (U*(2^0)^2))^2 ≤ 1 := by nlinarith
    apply hs.trans
    simp only [pow_zero,one_pow,mul_one,Nat.cast_one,div_one]
    exact hm.trans ((le_add_of_nonneg_right hd).trans (le_add_of_nonneg_right (by positivity)))
  | succ m ih =>
    have he : U*(2^(m+1))^2 = 4*(U*(2^m)^2) := by rw [pow_succ]; ring
    rw [he] at ht ⊢
    rw [pow_succ' (2:ℕ) m] at hk ⊢
    have hb' : 32*smoothCoeff*((2^m:ℕ):ℝ)^2 ≤ p*((U*(2^m)^2:ℕ):ℝ) := by
      rw [Nat.cast_mul,← mul_assoc p]
      push_cast
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    exact h.double_length hp hw hx ht (by positivity) (by omega) (by positivity)
      hb' (ih (by omega) (by omega))

end Track
end Dyson.Core.Pass
