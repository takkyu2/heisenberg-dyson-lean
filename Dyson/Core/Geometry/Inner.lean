module
public import Dyson.Core.Geometry.Dyadic

/-! Inner dyadic averages and the weighted point estimate. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

variable {c x : Point} {r k m n : ℕ} {H : Region} {f g E : Point → ℝ}

theorem radius_add (k m n : ℕ) : radius k (m+n) = radius (radius k m) n := by
  simp only [radius,pow_add,mul_assoc]

theorem contract {t : ℝ} (ht : 0 < t) : 272 / √(2*t) ≤ 204 / √t := by
  rw [sqrt_mul (by norm_num),div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (4:ℝ)/3 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h (sqrt_nonneg t)]

theorem inner_step (hk : 0 < k) (hr : radius k m ≤ r) (hx : near c x r)
    (h : Gradient (box c (7*r)) f E) :
    mean f k x ≤ mean f (radius k m) x + 272 / √k * √(localSum E (7*r) c) := by
  induction m generalizing k with
  | zero =>
    rw [radius_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ m ih =>
    have he : radius k (m+1) = radius (2*k) m := by rw [radius_succ,radius,radius]; ring
    rw [he] at hr ⊢
    have ht := (radius_ge (2*k) m).trans hr
    have hg : Gradient (box x (6*k)) f E := by
      have hi (y) (hy : near x y (6*k)) := (hx.trans hy).mono (show r+6*k ≤ 7*r by omega)
      exact ⟨h.nonneg,fun i j hi' hj e => h.edge _ _ (hi _ hi') (hi _ hj) e⟩
    have hm := (le_abs_self _).trans (mean_step hk (near_self _ _) hg)
    have hu := hm.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (localSum_mono h.nonneg (cube_subset hx (show r+6*k ≤ 7*r by omega)))) (by positivity))
    have hs := ih (k := 2*k) (by omega) hr
    push_cast at hs
    have hb := mul_le_mul_of_nonneg_right (contract (show 0 < (k:ℝ) by positivity))
      (sqrt_nonneg (localSum E (7*r) c))
    simp only [div_eq_mul_inv] at hb hu hs ⊢
    linarith

def costAt (k : ℕ) (b : ℝ) := vol 200 * (3*k*b + 272/√k)

def innerCost (E : Point → ℝ) (c : Point) (r k : ℕ) (b : ℝ) :=
  costAt k b * work E r c

theorem inner (h : Gradient H f E) (hr : 20 ≤ r) (hw : NoWall c (20*r) H 20)
    (hx : near c x r) (hk : 0 < k) (he : radius k m = r) :
    mean (extend H 20 f) k x ≤
      mean (extend H 20 f) r x + 272 / √k * (vol 200 * work E r c) := by
  have hg := h.extension (r := 7*r) (d := 20) (by decide) (hw.smaller (by omega))
  have ht := inner_step hk he.le hx hg
  rw [he] at ht
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (routed_root (r := r) h.nonneg (cubes_mono (by omega))) (by positivity)) _)

theorem smooth_holes (h : Gradient H f E) (hr : 20 ≤ r) (hw : NoWall c (20*r) H 20)
    (hk : k ≤ r) (w : Point → ℝ)
    (ho : ∀ i ∈ cube c r, w i ≠ 0 → reaches H 20 i) :
    ∑ i ∈ cube c r, w i * f i ≤
      ∑ i ∈ cube c r, w i * mean (extend H 20 f) k i +
        l2 (cube c r) w * (3*k*(vol 200 * work E r c)) := by
  have hg := h.extension (r := r+k) (d := 20) (by decide) (hw.smaller (by omega))
  have he : ∑ i ∈ cube c r, w i * f i = ∑ i ∈ cube c r, w i * extend H 20 f i := by
    refine sum_congr rfl fun i hi => ?_
    by_cases he : w i = 0
    · simp [he]
    · simp [extend,rep_self (ho i hi he)]
  rw [he]
  apply (smoothing_cost hg w).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (routed_root (r := r) h.nonneg (cubes_mono (by omega))) (by positivity)) (l2_pos _ _)) _

end Dyson.Core.Geometry
