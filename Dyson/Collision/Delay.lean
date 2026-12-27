module
public import Dyson.Collision.Diffuse

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}

variable {d : ℝ}

def slow (d : ℝ) (f : Site → ℝ) (p : Site) := (1-12*d)*f p + 12*d*step f p

theorem slow_mono (hd : 0 ≤ d) (hs : 24*d ≤ 1) {f g : Site → ℝ}
    (h : ∀ q, q ≠ 0 → f q ≤ g q) (hp : p ≠ 0) : slow d f p ≤ slow d g p := by
  exact add_le_add (mul_le_mul_of_nonneg_left (h p hp) (by linarith))
    (mul_le_mul_of_nonneg_left (step_mono hp h) (by positivity))

theorem top_fourier {g : Wave → ℝ} (hg : Integrable g cube) (hn : ∀ k, 0 ≤ g k) (q : Site) :
    Dyson.Cubic.fourier g q ≤ Dyson.Cubic.fourier g 0 := by
  simp only [Dyson.Cubic.fourier,mode_zero,one_mul]
  exact mean_le (mode_int q hg) hg (Eventually.of_forall fun k =>
    mul_le_of_le_one_left (hn k) (le_trans (le_abs_self _) (mode_abs _ _)))

theorem losing {g : Wave → ℝ} (hg : Integrable g cube) (hn : ∀ k, 0 ≤ g k) (hp : p ≠ 0) :
    step (Dyson.Cubic.fourier g) p ≤ Dyson.Cubic.fourier (fun k => symbol k*g k) p := by
  let f := Dyson.Cubic.fourier g
  have he : ∀ v : Site, tickets f p v ≤ 2*f (p+v) := by
    intro v;unfold tickets
    split
    next ha =>
      rw [ha,two_mul];exact add_le_add (top_fourier hg hn _) (top_fourier hg hn _)
    exact le_rfl
  rw [step,ite_eq_right hp]
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=dirs) fun v _ => he v)
    (by norm_num : (0:ℝ) ≤ 12)).trans ?_
  rw [← Finset.mul_sum,sum_dirs]
  simp only [← sub_eq_add_neg]
  change 2*six (Dyson.Cubic.fourier g) p /12 ≤ _
  rw [fourier_six hg];linarith

def light (d : ℝ) (k : Wave) := 1-4*d*D k
def smog (d : ℝ) (n : ℕ) (k : Wave) := light d k ^n * kernel k

@[fun_prop] theorem cont_light (d : ℝ) : Continuous (light d) := by unfold light D S X Y Z;fun_prop

theorem light_range (hd : 0 ≤ d) (hs : 24*d ≤ 1) (k : Wave) :
    0 ≤ light d k ∧ light d k ≤ 1 := by
  unfold light
  constructor <;> nlinarith [den_nn k,den_le k]

theorem smog_int (hd : 0 ≤ d) (hs : 24*d ≤ 1) (n : ℕ) : Integrable (smog d n) cube := by
  apply kernel_int.bdd_mul (c:=(1:ℝ)) (by fun_prop)
  filter_upwards with k
  rw [Real.norm_eq_abs,abs_pow,abs_of_nonneg (light_range hd hs k).1]
  exact pow_le_one₀ (light_range hd hs k).1 (light_range hd hs k).2

theorem smog_next (d : ℝ) (n : ℕ) (p : Site) (h : Integrable (smog d n) cube) :
    Dyson.Cubic.fourier (smog d (n+1)) p =
    (1-12*d)*Dyson.Cubic.fourier (smog d n) p +
      12*d*Dyson.Cubic.fourier (fun k => symbol k*smog d n k) p := by
  have hg : Integrable (fun k => symbol k*smog d n k) cube := by
    refine h.bdd_mul (c:=1) (by fun_prop) ?_
    filter_upwards with k;rw [Real.norm_eq_abs];exact symbol_le k
  unfold Dyson.Cubic.fourier
  rw [← mean_scale,← mean_scale,← mean_plus ((mode_int p h).const_mul _) ((mode_int p hg).const_mul _)]
  apply congrArg mean;funext k
  unfold smog light D symbol
  rw [pow_succ];ring

theorem slow_green (hd : 0 ≤ d) (hs : 24*d ≤ 1) (n : ℕ) (hp : p ≠ 0) :
    (slow d)^[n] green p ≤ Dyson.Cubic.fourier (smog d n) p := by
  induction n generalizing p with
  | zero =>
    rw [iterate_zero_apply,show smog d 0 = kernel by funext; simp [smog]]
    exact le_rfl
  | succ n ih =>
    have hi := smog_int hd hs n
    rw [iterate_succ_apply',smog_next d n p hi]
    apply (slow_mono hd hs (fun q hq => ih hq) hp).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (losing hi (fun k =>
      mul_nonneg (pow_nonneg (light_range hd hs k).1 _) (ker_nn k)) hp) (by positivity))

theorem smog_le (hd : 0 ≤ d) (hs : 24*d ≤ 1) (n : ℕ) (k : Wave) :
    smog d n k ≤ damp (2*(n:ℝ)*d) k := by
  apply mul_le_mul_of_nonneg_right _ (ker_nn k)
  rw [spectral,show -2*(2*(n:ℝ)*d)*D k = n*(-4*d*D k) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (light_range hd hs k).1
  exact le_trans (by unfold light;apply le_of_eq;ring) (Real.add_one_le_exp (-4*d*D k))

theorem delay (hd : 0 ≤ d) (hs : 24*d ≤ 1) (hn : 1 ≤ n*d) (hp : p ≠ 0) :
    (slow d)^[n] potential p ≤ 3000/√(n*d) := by
  have hb : ∀ m q, q ≠ 0 → (slow d)^[m] potential q ≤ 2*(slow d)^[m] green q := by
    intro m
    induction m with
    | zero => exact major
    | succ m ih =>
      intro q hq
      rw [iterate_succ_apply',iterate_succ_apply' (slow d) _ green]
      apply (slow_mono hd hs ih hq).trans
      rw [slow,step_scale,slow];apply le_of_eq;ring
  apply (hb n p hp).trans
  have hi := smog_int hd hs n
  have he : Dyson.Cubic.fourier (smog d n) p ≤ tail (2*(n:ℝ)*d) := by
    apply (top_fourier hi (fun k =>
      mul_nonneg (pow_nonneg (light_range hd hs k).1 _) (ker_nn k)) p).trans
    simp only [Dyson.Cubic.fourier,mode_zero,one_mul]
    exact mean_le hi (damp_int (by positivity)) (Eventually.of_forall (smog_le hd hs n))
  have ht : n*d ≤ 2*(n:ℝ)*d := by nlinarith
  have h := (slow_green hd hs n hp).trans (he.trans (tail_bound (hn.trans ht)))
  rw [show (3000:ℝ)/√(n*d) = 2*(1500/√(n*d)) by ring]
  exact mul_le_mul_of_nonneg_left (h.trans
    (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt ht))) (by norm_num)

end Dyson.Collision
