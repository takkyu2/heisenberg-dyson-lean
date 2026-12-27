module
public import Dyson.Core.Pass.Dissipation

/-! Average a discrete Nash inequality over a time window.
The error keeps the actual number of bad observations. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network Real

def smoothCoeff : ℝ := 18 * vol 200 ^ 2
def massCoeff : ℝ := 2 * vol 60

theorem smooth_pos : 0 < smoothCoeff := by unfold smoothCoeff; have := vol_pos 200; positivity
theorem mass_pos : 0 < massCoeff := by unfold massCoeff; exact mul_pos (by norm_num) (vol_pos _)

variable {L : ℕ} [NeZero L] {r n N t k m : ℕ} {p : ℝ} {x : Site L}
variable {w : Site L → ℝ} {B : Finset (Site L)}

theorem nash_bound (hw : Packet B w) (h : Window L r n) (x : Site L)
    (hk : k ≤ r) (hk' : 0 < k) :
    norm2 w ≤ massCoeff / (k:ℝ)^3 + smoothCoeff * k^2 * dirichlet B w +
      2*(leak w x r + bad B x r n) := by
  have he := hw.nash h x hk
  have ha := sq_nonneg (l2 univ w - 3*k*(vol 200 * √(2*dirichlet B w)))
  rw [sub_sq,mul_pow,mul_pow (vol 200),sq_sqrt
    (mul_nonneg (by norm_num) (dirichlet_pos B w))] at ha
  have hv := div_le_div_of_nonneg_left (vol_pos 60).le
    (show 0 < (k:ℝ)^3 by positivity) (vol_lower k)
  rw [norm2_eq,massCoeff,smoothCoeff,mul_div_assoc]
  nlinarith

namespace Track
variable (a : Track L)

def outlay (r n : ℕ) (x : Site L) (t : ℕ) :=
  leak (a.spread x t) x r + bad (a.state t) x r n

def errors (r n N : ℕ) (x : Site L) :=
  ∑ t ∈ range (N+1), a.outlay r n x t

variable {a}

theorem Valid.outlay_pos (h : a.Valid p N) (hx : x ∉ a.state 0) (ht : t ≤ N) :
    0 ≤ a.outlay r n x t :=
  add_nonneg ((h.packet ht hx).leak_pos _ _) (bad_pos _ _ _ _)

theorem Valid.errors_pos (h : a.Valid p N) (hx : x ∉ a.state 0) :
    0 ≤ a.errors r n N x := sum_nonneg fun _ hi =>
  h.outlay_pos hx (Nat.le_of_lt_succ (mem_range.mp hi))

theorem Valid.sub_errors (h : a.Valid p N) (hx : x ∉ a.state 0) (ht : t+m ≤ N+1) :
    ∑ i ∈ range m, a.outlay r n x (t+i) ≤ a.errors r n N x := by
  rw [← sum_image (add_right_injective t).injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hi _ =>
    h.outlay_pos hx (Nat.le_of_lt_succ (mem_range.mp hi)))
  intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (by have := mem_range.mp hj; omega)

theorem Valid.phase (h : a.Valid p N) (hp : 0 ≤ p) (hw : Window L r n)
    (hx : x ∉ a.state 0) (ht : t+m ≤ N) (hk : k ≤ r) (hk' : 0 < k) :
    p * m * norm2 (a.spread x (t+m)) ≤
      p*m*(massCoeff/(k:ℝ)^3) +
      smoothCoeff*k^2*(norm2 (a.spread x t) + a.loss N) + 2*p*a.errors r n N x := by
  let D := fun i => dirichlet (a.state (t+i)) (a.spread x (t+i))
  have hb (i) (hi : i ∈ range m) :
      norm2 (a.spread x (t+m)) ≤ massCoeff / (k:ℝ)^3 + smoothCoeff*k^2*D i +
        2*a.outlay r n x (t+i) := by
    have ha : t+i ≤ t+m := by have := mem_range.mp hi; omega
    exact (h.shrink _ ha ht).trans (nash_bound (h.packet (ha.trans ht) hx) hw x hk hk')
  have he := sum_le_sum hb
  simp only [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← Finset.mul_sum] at he
  have hs : p * ∑ i ∈ range m, D i ≤ norm2 (a.spread x t) + a.loss N :=
    (h.smooth x ht).trans (add_le_add_left (sub_le_self _ (norm2_pos _)) _)
  have hf := mul_le_mul_of_nonneg_left hs (mul_nonneg smooth_pos.le (sq_nonneg (k:ℝ)))
  have hu := h.sub_errors (r := r) (n := n) hx (show t+m ≤ N+1 by omega)
  linarith [mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left hu hp]

end Track
end Dyson.Core.Pass
