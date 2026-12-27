module
public import Dyson.Core.Bridge.Amount

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}
variable {τ A : ℝ}
variable {i : Ω} {δ : ℝ}


def baseBill (d : ℕ) (A : ℝ) := fixedPrice d * (upfront d + 49^3*A)
def onceBill (d : ℕ) (A : ℝ) := fixedPrice d * (1 + 49^3*A)

theorem baseBill_pos (d : ℕ) (hA : 0 ≤ A) : 0 ≤ baseBill d A := by
  unfold baseBill upfront penalty
  exact mul_nonneg (fixed_nonneg _) (by positivity)

theorem onceBill_pos (d : ℕ) (hA : 0 ≤ A) : 0 ≤ onceBill d A := by
  unfold onceBill
  exact mul_nonneg (fixed_nonneg _) (by positivity)

variable {E : Meter L Ω}

theorem local_expense (hz : z ∈ Set.Icc (0:ℝ) 1) (hj : 0 < j)
    (hE : ∀ i B, active a₀ i B → ∀ x, 0 ≤ E i B x)
    (hA : 0 ≤ A) (hC : amount a₀ z E ≤ A*τ^2*(L:ℝ)^3) :
    amount a₀ z (fun i B => around (24*j) (E i B)) ≤
      49^3*(j:ℝ)^3 * (A*τ^2*(L:ℝ)^3) := by
  refine (amount_ball hz _ hE).trans ?_
  have he := vol_scale hj 24
  norm_num at he
  rw [show (49:ℝ)^3 = 117649 by norm_num]
  exact (mul_le_mul_of_nonneg_left hC (vol_pos _).le).trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem Tests.stage (h : Tests a₀ z p d t w ρ) (hl : 3*j < L) (hj : 20*d ≤ j)
    (ha : (tax d:ℝ)*ρ^27*thinTax ≤ 1) (hτ : 0 < τ)
    (hE : ∀ i B, active a₀ i B → ∀ x, 0 ≤ E i B x)
    (hA : 0 ≤ A) (hC : amount a₀ z E ≤ A*τ^2*(L:ℝ)^3) :
    amount a₀ z (fun i B x => scalePay B p d (t i) (w i) τ (E i B) x j) ≤
      (baseBill d A * τ*(L:ℝ)^3)/(j:ℝ)^2 := by
  have hd := h.wide
  have hj' : 0 < j := by omega
  let F : Meter L Ω := fun i B x => signOf (raiseAt B p d (t i) (w i) x j)
  have hh : amount a₀ z F ≤ upfront d/(j:ℝ)^13 * (L:ℝ)^3 :=
    amount_local _ _ _ fun x => (le_div_iff₀ (by positivity)).mpr (h.bill hl hj ha x)
  unfold scalePay
  rw [amount_fund]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hh (by positivity))
    (div_le_div_of_nonneg_right (local_expense h.field hj' hE hA hC) (by positivity)))
    (fixed_nonneg d)).trans_eq ?_
  rw [baseBill]
  field_simp
theorem amount_buffer (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r)
    (hτ : 0 < τ) (hE : ∀ i B, active a₀ i B → ∀ x, 0 ≤ E i B x)
    (hA : 0 ≤ A) (hC : amount a₀ z E ≤ A*τ^2*(L:ℝ)^3) :
    amount a₀ z (fun i B => buffer d r (E i B)) ≤
      onceBill d A * τ*r^11*(L:ℝ)^3 := by
  have he : amount a₀ z (fun _ _ _ => 1) ≤ 1*(L:ℝ)^3 :=
    amount_local _ _ _ fun _ => (assess_const _ _ hz _).le
  apply (amount_le hz (H := fun i B x => fund d r τ 1 (around (24*r) (E i B) x))
    (fun i B hi x => fund_bound hτ hr (hE i B hi) x)).trans
  rw [amount_fund]
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk : 49^3*(r:ℝ)^3 * (A*τ^2*(L:ℝ)^3)/(τ*r^5) ≤ 49^3*A*τ*r^11*(L:ℝ)^3 := by
    rw [div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 3 ≤ 16))
      (by positivity : (0:ℝ) ≤ 49^3*A*τ^2*(L:ℝ)^3) using 1 <;> ring
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity))
    ((div_le_div_of_nonneg_right (local_expense hz hr hE hA hC) (by positivity)).trans hk))
    (fixed_nonneg d)).trans_eq
  rw [onceBill]; ring

def series : ℝ := ∑' i : ℕ, 1/(i:ℝ)^2

theorem series_pos : 0 ≤ series := tsum_nonneg fun _ => by positivity

theorem Tests.outlay (h : Tests a₀ z p d t w ρ) (hl : 3*r < L)
    (ha : (tax d:ℝ)*ρ^27*thinTax ≤ 1) (hτ : 0 < τ)
    (hE : ∀ i B, active a₀ i B → ∀ x, 0 ≤ E i B x)
    (hA : 0 ≤ A) (hC : amount a₀ z E ≤ A*τ^2*(L:ℝ)^3) :
    amount a₀ z (fun i B x => scaleSum B p d (t i) (w i) τ (E i B) x r) ≤
      series * baseBill d A * τ*(L:ℝ)^3 := by
  have ht : Summable fun i : ℕ => 1/(i:ℝ)^2 := by
    simpa only [Real.rpow_natCast] using (Real.summable_one_div_nat_rpow.mpr
      (by norm_num : (1:ℝ) < (↑(2:ℕ):ℝ)))
  unfold scaleSum
  rw [amount_swap]
  refine (sum_le_sum (fun j hj => h.stage (by have := (mem_Icc.mp hj).2; omega)
    (mem_Icc.mp hj).1 ha hτ hE hA hC)).trans ?_
  have hm (j : ℕ) : (baseBill d A*τ*(L:ℝ)^3)/(j:ℝ)^2 =
      (1/(j:ℝ)^2)*(baseBill d A*τ*(L:ℝ)^3) := by ring
  simp only [hm,← Finset.sum_mul]
  rw [mul_assoc series, mul_assoc series]
  exact mul_le_mul_of_nonneg_right (ht.sum_le_tsum _ (fun j _ => by positivity))
    (by have := baseBill_pos d hA; positivity)

end Dyson.Core.Bridge
