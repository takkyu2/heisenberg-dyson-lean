module
public import Dyson.Growth.Size

@[expose] public section
noncomputable section
namespace Dyson.Growth
open Finset Filter Topology Real
open scoped Classical

variable {f g : ℝ → ℝ} {a b c : ℝ} {n : ℕ}

theorem Size.ceil (h : Size a f) (ha : 0 ≤ a) : Size a (fun s => ⌈f s⌉₊) := by
  apply (h.abs.sum ((Size.const 1).weaken ha)).mono
  filter_upwards with s
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases hf : f s ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hf,Nat.cast_zero];positivity
  exact (Nat.ceil_lt_add_one (not_le.mp hf).le).le.trans (add_le_add (le_abs_self _) (le_refl _))

theorem Size.to_zero (h : Size a f) (ha : a < 0) : Tendsto f atTop (𝓝 0) := by
  have hv := tendsto_rpow_neg_atTop (show 0 < -(a/2) by linarith)
  rw [neg_neg] at hv
  apply squeeze_zero_norm' _ hv
  simpa only [Real.norm_eq_abs] using h (a/2) (by linarith)

theorem Fast.root (h : Fast f) : Fast (fun s => √(f s)) := by
  intro a;apply (h (2*a)).root.weaken;linarith

theorem Fast.mul (h : Fast f) (k : Size a g) : Fast (fun s => f s*g s) :=
  fun b => ((h (b-a)).mul k).weaken (by linarith)

theorem Size.mul_fast (h : Size a f) (k : Fast g) : Fast (fun s => f s*g s) :=
  fun b => (h.mul (k (b-a))).weaken (by linarith)

theorem Fast.sum (h : Fast f) (k : Fast g) : Fast (fun s => f s+g s) :=
  fun a => (h a).sum (k a)

theorem Fast.const (h : Fast f) (a : ℝ) : Fast (fun s => a*f s) :=
  (Size.const a).mul_fast h

theorem Fast.div (h : Fast f) (b : ℝ) : Fast (fun s => f s/s^b) :=
  fun a => ((h (a+b)).div b).weaken (by linarith)

theorem Fast.mono (h : Fast f) (he : ∀ᶠ s in atTop, |g s| ≤ f s) : Fast g :=
  fun a => (h a).mono he

theorem Fast.congr (h : Fast f) (he : ∀ᶠ s in atTop, f s = g s) : Fast g :=
  fun a => (h a).congr he

theorem Fast.bound (h : Fast f) (a : ℝ) : ∀ᶠ s in atTop, f s ≤ s^a :=
  (h (a-1)).bound (by linarith)

def gauge (s : ℝ) := (log s)^2
def height (s : ℝ) := ⌈gauge s⌉₊

theorem gauge_nn (s : ℝ) : 0 ≤ gauge s := sq_nonneg _
theorem gauge_inf : Tendsto gauge atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
  tendsto_log_atTop

theorem gauge_size : Size 0 gauge := (Size.log.pow 2).weaken (by norm_num)

theorem height_size : Size 0 (fun s => (height s:ℝ)) := gauge_size.ceil le_rfl

theorem quick (hc : 0 < c) (b : ℝ) : Fast (fun s => exp (b-c*gauge s)) := by
  intro _ a _
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (max b 0))),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((max b 0-a)/c))] with s hs ht hu
  rw [abs_of_pos (exp_pos _),Real.rpow_def_of_pos hs,exp_le_exp,gauge]
  have hl := (max_le_iff.mp ht)
  have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hu) (zero_le_one.trans hl.1)
  linarith only [hv,le_max_left b 0,le_mul_of_one_le_right (le_max_right b 0) hl.1]

theorem pow_height : ∀ᶠ s in atTop, 1+s ≤ (2:ℝ)^height s := by
  have he := quick (show 0 < log 2 by exact Real.log_pos (by norm_num)) 0
  filter_upwards [he.bound (-2),eventually_ge_atTop (2:ℝ)] with s hs ht
  have hp : 0 < s := by linarith
  rw [zero_sub,exp_neg,rpow_neg hp.le,rpow_two,inv_le_inv₀ (exp_pos _) (by positivity)] at hs
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
  exact (show 1+s ≤ s^2 by nlinarith).trans (hs.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (log_pos (by norm_num)).le)))

end Dyson.Growth
