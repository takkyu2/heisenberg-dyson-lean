module
public import Dyson.Core.Geometry.Poincare

/-! The two parts of one dyadic mean comparison. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real

variable {c x : Point} {r d e s t : ℕ} {H : Region} {f E : Point → ℝ}

def price (d r : ℕ) : ℝ := vol (10*d) / √r

def work (E : Point → ℝ) (r : ℕ) (x : Point) := √(localSum E (20*r) x)

theorem price_nonneg (d r : ℕ) : 0 ≤ price d r :=
  div_nonneg (vol_pos _).le (sqrt_nonneg _)

theorem work_nonneg (E : Point → ℝ) (r : ℕ) (x : Point) : 0 ≤ work E r x := sqrt_nonneg _

theorem work_mono (h : ∀ i, 0 ≤ E i) (ht : cube x (20*s) ⊆ cube c (20*r)) :
    work E s x ≤ work E r c := sqrt_le_sqrt (localSum_mono h ht)

theorem routed_root (h : ∀ i, 0 ≤ E i)
    (ht : cube x (s+10*d) ⊆ cube c (20*r)) :
    √(localSum (routed E d) s x) ≤ vol (10*d) * work E r c := by
  apply (sqrt_le_left (mul_nonneg (vol_pos _).le (work_nonneg _ _ _))).mpr
  rw [mul_pow,work,sq_sqrt (localSum_nonneg h _ _)]
  exact (sum_routed h x s d).trans (mul_le_mul_of_nonneg_left (localSum_mono h ht) (sq_nonneg _))

theorem mean_change (h : Gradient H f E) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ r)
    (he : d ≤ e) (he' : e ≤ 2*d) (hw : NoWall c (20*r) H d) (hv : NoWall c (40*r) H e) :
    |mean (extend H d f) (2*r) c - mean (extend H e f) (2*r) c| ≤
      price d r * work E r c := by
  rw [← mean_sub]
  apply le_of_sq_le_sq _ (mul_nonneg (price_nonneg _ _) (work_nonneg _ _ _))
  rw [sq_abs]
  refine (mean_sq _ _ _).trans ?_
  have hm : ∑ x ∈ cube c (2*r), (extend H d f x - extend H e f x)^2 ≤
      vol (10*d)^2 * localSum E (20*r) c := by
    refine le_trans (b := localSum (routed E d) (2*r) c) (sum_le_sum fun i hi =>
      h.scale hd he he' (hw.restrict (mem_cube.mp hi) (by omega))
        (hv.restrict (mem_cube.mp hi) (by omega))) ?_
    exact (sum_routed h.nonneg _ _ _).trans (mul_le_mul_of_nonneg_left
      (localSum_mono h.nonneg (cubes_mono (by omega))) (sq_nonneg _))
  rw [mean,price,work,mul_pow,div_pow,sq_sqrt (by positivity : 0 ≤ (r:ℝ)),
    sq_sqrt (localSum_nonneg h.nonneg _ _),div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right hm (vol_pos _).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (localSum_nonneg h.nonneg _ _))
      (by positivity) ?_)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact le_trans (le_self_pow₀ hr' (by decide : (3:ℕ) ≠ 0))
    ((vol_lower _).trans (vol_mono (by omega)))

theorem enlarge (h : Gradient H f E) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ r)
    (hx : near c x r) (hw : NoWall c (20*r) H d) :
    |mean (extend H d f) r x - mean (extend H d f) (2*r) c| ≤
      68 * price d r * work E r c := by
  have hg := h.extension (r := 6*r) hd (hw.smaller (by omega))
  refine (mean_step hr hx hg).trans ?_
  have he := routed_root (d := d) (s := 6*r) (r := r) (x := c) (c := c) h.nonneg
    (cubes_mono (by omega))
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 68/√r)).trans_eq (by
    unfold price; ring)

theorem iterate_mean (h : Gradient H f E) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ r)
    (he : d ≤ e) (he' : e ≤ 2*d) (hx : near c x r)
    (hw : NoWall c (20*r) H d) (hv : NoWall c (40*r) H e) :
    mean (extend H d f) r x ≤ mean (extend H e f) (2*r) c + 69 * price d r * work E r c := by
  linarith [(le_abs_self _).trans (enlarge h hr hd hd' hx hw),
    (le_abs_self _).trans (mean_change h hr hd hd' he he' hw hv)]

theorem end_mean (h : Gradient H f E) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ r)
    (hw : NoWall c (20*r) H d) {T : Finset Point} (ht : T ⊆ cube c r)
    (hk : (r:ℝ)^3 ≤ 16*(T.card:ℝ)) (ho : ∀ i ∈ T, reaches H d i) :
    mean (extend H d f) r c ≤ average T f + 68 * price d r * work E r c := by
  have hg := h.extension (r := 3*r) hd (hw.smaller (by omega))
  have he := (le_abs_self _).trans (sub_mean hg ht hk hr)
  have hm : average T (extend H d f) = average T f := by
    unfold average
    rw [sum_congr rfl (g := f) (fun i hi => by simp [extend,rep_self (ho _ hi)])]
  rw [hm] at he
  rw [← sub_le_iff_le_add']
  exact he.trans ((mul_le_mul_of_nonneg_left (routed_root (r := r) h.nonneg (cubes_mono (by omega)))
    (by positivity : (0:ℝ) ≤ 68/√r)).trans_eq (by unfold price; ring))

end Dyson.Core.Geometry
