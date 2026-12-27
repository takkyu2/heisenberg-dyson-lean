module
public import Dyson.Core.Geometry.Mean

/-! Cube Poincaré inequality and the mean on any sufficiently large
subcollection. All constants are independent of the period. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

variable {c x : Point} {r s : ℕ} {f g E : Point → ℝ}

theorem double_diff (h : Gradient (box c (3*r)) f E) :
    ∑ i ∈ cube c r, ∑ j ∈ cube c r, (f j - f i)^2 ≤
      vol (2*r) * ((6*r)^2 * localSum E (3*r) c) := by
  calc
    _ ≤ ∑ i ∈ cube c r, ∑ j ∈ cube i (2*r), (f j - f i)^2 := by
      refine sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg
        (cube_subset (mem_cube.mp hi).symm (by omega)) (fun _ _ _ => sq_nonneg _)
    _ = ∑ y ∈ cube 0 (2*r), ∑ i ∈ cube c r, (f (i+y) - f i)^2 := by
      rw [sum_comm (s := cube 0 (2*r))]
      refine sum_congr rfl fun i _ => ?_
      rw [← translate_cube i,Finset.sum_image (add_right_injective i).injOn]
    _ ≤ _ := by
      have he : r + 2*r = 3*r := by omega
      have h' : Gradient (box c (r+2*r)) f E := by rw [he]; exact h
      have hs (y) (hy : y ∈ cube 0 (2*r)) := shift_sq h' (mem_cube.mp hy)
      simp only [he,Nat.cast_mul,Nat.cast_ofNat,show (3:ℝ)*(2*r)=6*r by ring] at hs
      exact (sum_le_card_nsmul _ _ _ hs).trans_eq (by rw [nsmul_eq_mul,card_real])

theorem vol_twice (r : ℕ) : vol (2*r) ≤ 8 * vol r := by
  rw [show (8:ℝ) = 2^3 by norm_num,vol,vol,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem poincare (h : Gradient (box c (3*r)) f E) :
    ∑ i ∈ cube c r, (mean f r c - f i)^2 ≤ 288*r^2*localSum E (3*r) c := by
  calc
    _ ≤ ∑ i ∈ cube c r, mean (fun j => (f j - f i)^2) r c := by
      refine sum_le_sum fun i _ => ?_
      simpa only [mean_sub,mean_const] using mean_sq (fun j => f j - f i) r c
    _ ≤ _ := by
      simp only [mean,localSum,← Finset.sum_div]
      rw [div_le_iff₀ (vol_pos _)]
      have hn := localSum_nonneg h.nonneg (3*r) c
      exact (double_diff h).trans
        ((mul_le_mul_of_nonneg_right (vol_twice r) (mul_nonneg (sq_nonneg _) hn)).trans_eq
          (by unfold localSum; ring))

def average (T : Finset Point) (f : Point → ℝ) := (∑ i ∈ T, f i) / T.card

theorem avg_cube (f : Point → ℝ) (r : ℕ) (c : Point) :
    average (cube c r) f = mean f r c := by rw [average,card_real]; rfl

theorem avg_cost (T : Finset Point) (ht : T.Nonempty) (f : Point → ℝ) (a : ℝ) :
    T.card * (a - average T f)^2 ≤ ∑ i ∈ T, (a - f i)^2 := by
  have hn : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have he := cs_sum T (fun i => a-f i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hn
  exact le_trans (le_of_eq (by rw [average]; field_simp)) he

theorem sub_mean (h : Gradient (box c (3*r)) f E) {T : Finset Point} (ht : T ⊆ cube c r)
    (hk : (r:ℝ)^3 ≤ 16*(T.card:ℝ)) (hr : 0 < r) :
    |mean f r c - average T f| ≤ (68 / √r)*√(localSum E (3*r) c) := by
  have hp : 0 < (r:ℝ) := by positivity
  have ht' : 0 < (T.card:ℝ) := by nlinarith [pow_pos hp 3]
  have h0 := avg_cost T (card_pos.mp (by exact_mod_cast ht')) f (mean f r c)
  have hb := h0.trans ((sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => sq_nonneg _)).trans (poincare h))
  have hn := localSum_nonneg h.nonneg (3*r) c
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,div_pow,sq_sqrt hp.le,sq_sqrt hn,div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (mean f r c - average T f)),
    mul_nonneg (pow_nonneg hp.le 2) hn]

theorem vol_lower (r : ℕ) : (r:ℝ)^3 ≤ vol r := by
  unfold vol; exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem mean_step (hr : 0 < r) (hx : near c x r)
    (h : Gradient (box c (6*r)) f E) :
    |mean f r x - mean f (2*r) c| ≤ (68 / √r)*√(localSum E (6*r) c) := by
  have he : 3*(2*r) = 6*r := by omega
  have hk : ((↑(2*r:ℕ)):ℝ)^3 ≤ 16*((cube x r).card:ℝ) := by
    rw [card_real]; push_cast; linarith [vol_lower r,vol_pos r]
  have hm := sub_mean (r := 2*r) (c := c) (by rw [he]; exact h)
    (cube_subset hx (by omega)) hk (by omega)
  rw [abs_sub_comm,avg_cube,he] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) (sqrt_nonneg _))
  exact sqrt_le_sqrt (by exact_mod_cast (show r ≤ 2*r by omega))

end Dyson.Core.Geometry
