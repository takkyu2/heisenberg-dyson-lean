module
public import Dyson.Core.Geometry.Shift

/-! Local smoothing in a cube, with a free smoothing radius. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

def mean (f : Point → ℝ) (r : ℕ) (x : Point) := localSum f r x / vol r

variable {c x y : Point} {r s : ℕ} {f g E : Point → ℝ}

theorem translate_cube (x : Point) (r : ℕ) : (cube 0 r).image (x+·) = cube x r := by
  ext y
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_cube.mpr (by simpa using (mem_cube.mp hz).shift x)
  · intro h
    refine mem_image.mpr ⟨y-x,mem_cube.mpr ?_,by abel⟩
    intro i; have := mem_cube.mp h i; simp only [Pi.zero_apply,Pi.sub_apply]; omega

theorem mean_const (a : ℝ) (r : ℕ) (x : Point) : mean (fun _ => a) r x = a := by
  rw [mean,localSum,sum_const,nsmul_eq_mul,card_real,mul_div_cancel_left₀ _ (vol_pos _).ne']

theorem mean_sub (f g : Point → ℝ) (r : ℕ) (x : Point) :
    mean (fun y => f y - g y) r x = mean f r x - mean g r x := by
  simp only [mean,localSum,Finset.sum_sub_distrib,sub_div]

theorem mean_sq (f : Point → ℝ) (r : ℕ) (x : Point) :
    mean f r x ^ 2 ≤ mean (fun i => f i^2) r x := by
  have h := cs_sum (cube x r) f
  rw [card_real] at h
  rw [mean,mean,div_pow,div_le_div_iff₀ (pow_pos (vol_pos _) _) (vol_pos _)]
  unfold localSum
  rw [sq (vol r)]
  exact (mul_le_mul_of_nonneg_right h (vol_pos r).le).trans_eq (by ring)

theorem mean_shift (f : Point → ℝ) (r : ℕ) (x : Point) :
    mean f r x = (∑ y ∈ cube 0 r, f (x+y)) / vol r := by
  rw [mean,localSum,← translate_cube x r,Finset.sum_image (add_right_injective x).injOn]

theorem smoothing (h : Gradient (box c (r+s)) f E) :
    ∑ i ∈ cube c r, (mean f s i - f i)^2 ≤ (3*(s:ℝ))^2 * localSum E (r+s) c := by
  calc
    _ ≤ ∑ i ∈ cube c r, mean (fun j => (f j - f i)^2) s i := by
      refine sum_le_sum fun i _ => ?_
      simpa only [mean_sub,mean_const] using mean_sq (fun j => f j - f i) s i
    _ = (∑ y ∈ cube 0 s, ∑ i ∈ cube c r, (f (i+y) - f i)^2) / vol s := by
      simp only [mean_shift,← Finset.sum_div]; rw [sum_comm]
    _ ≤ _ := by
      rw [div_le_iff₀ (vol_pos _),mul_comm _ (vol s)]
      exact (sum_le_card_nsmul _ _ _ (fun _ hy => shift_sq h (mem_cube.mp hy))).trans_eq
        (by rw [nsmul_eq_mul,card_real])

theorem smoothing_cost (h : Gradient (box c (r+s)) f E) (w : Point → ℝ) :
    ∑ i ∈ cube c r, w i * f i ≤ ∑ i ∈ cube c r, w i * mean f s i +
      l2 (cube c r) w * (3*s*√(localSum E (r+s) c)) := by
  rw [← sub_le_iff_le_add',← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hg := sum_mul_le_sqrt_mul_sqrt (cube c r) w (fun i => f i - mean f s i)
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (sqrt_le_left (by positivity)).mpr
  rw [mul_pow,sq_sqrt (localSum_nonneg h.nonneg _ _)]
  simpa only [sub_sq_comm] using smoothing h

end Dyson.Core.Geometry
