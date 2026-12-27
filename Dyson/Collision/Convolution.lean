module
public import Dyson.Collision.Band

@[expose] public section
noncomputable section
namespace Dyson.Collision
open Finset Filter Topology Real MeasureTheory Dyson.Cubic Dyson.Thermal
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {t v s r C T u₀ : ℝ} {n m j : ℕ} {p q a b : Site}
variable {d : ℝ} {k : Wave} {e : Site}

variable {b₀ ε : ℝ} {F : Wave → ℝ}

theorem choose (hd : 0 < d) (hs : 24*d ≤ 1) (h : 1 ≤ b₀) :
    ∃ m : ℕ, b₀^2 ≤ m*d ∧ m*d ≤ 2*b₀^2 := by
  refine ⟨⌈b₀^2/d⌉₊,(div_le_iff₀ hd).mp (Nat.le_ceil _),?_⟩
  have ht := (Nat.ceil_lt_add_one (show 0 ≤ b₀^2/d by positivity))
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hd] at ht
  nlinarith

theorem decay (h : 2 ≤ b₀) (hr : 1 ≤ r) :
    100000/(r*b₀)*heat (r*b₀^8/4) 0 ≤ 100000000/(r^2*b₀^13) := by
  have hp : 0 < b₀ := by linarith
  have hq : 0 < r := by linarith
  have hh := le_mul_of_one_le_left (show 0 ≤ b₀^8 by positivity) hr
  have ht : 1 ≤ r*b₀^8/4 := by linarith only [hh,pow_le_pow_left₀ (by norm_num) h 8]
  have hu : b₀^4/2 ≤ √(r*b₀^8/4) := by
    rw [Real.le_sqrt (by positivity) (by positivity)];linarith only [hh]
  have ha := (return_bound ht).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hu)
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 400000/(r^2*b₀^9) by positivity)
  convert hb using 1 <;> field_simp <;> ring

theorem weigh_point (hd : 0 < d) (hs : 24*d ≤ 1) (h : 1 ≤ b₀) (hr : 1 ≤ r)
    (ht : (n:ℝ)*d = b₀^8/2) (HF : |F k - bonus d n k| ≤ ε) :
    |spectral (r*b₀^8-b₀^8/2) k*F k + b₀^8*Q*(axialCost k*spectral (r*b₀^8) k)| ≤
      100000/(r*b₀)*spectral (r*b₀^8/4) k + (dust (b₀^8/2) d + ε) := by
  obtain ⟨m,hm,hm'⟩ := choose hd hs h
  have he := continuum hd.le hs ((one_le_pow₀ h).trans hm) n k
  rw [ht,show 2*(b₀^8/2) = b₀^8 by ring] at he
  let w := spectral (r*b₀^8-b₀^8/2) k
  have hw : 0 ≤ w := spec_nn _ _
  have hv : w ≤ 1 := spec_le (by nlinarith [le_mul_of_one_le_left (show 0 ≤ b₀^8 by positivity) hr]) k
  have hz : spectral (r*b₀^8) k = w * spectral (b₀^8/2) k := by
    unfold w;rw [← spec_add,sub_add_cancel]
  rw [hz,show spectral (r*b₀^8-b₀^8/2) k*F k + b₀^8*Q*(axialCost k*(w*spectral (b₀^8/2) k)) =
    w*((bonus d n k+b₀^8*Q*axialCost k*spectral (b₀^8/2) k)+(F k-bonus d n k))
      by unfold w;ring,abs_mul,abs_of_nonneg hw]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add he HF)) hw).trans
  rw [add_assoc,mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (action_bound h hm hm' k) hw).trans (absorb h hr k)
  exact mul_le_of_le_one_left (add_nonneg (by unfold dust;positivity)
    (le_trans (abs_nonneg _) HF)) hv

def charge (s r : ℝ) (F : Wave → ℝ) :=
  mean (fun k => spectral (r*s-s/2) k * F k)

theorem integrate (hd : 0 < d) (hs : 24*d ≤ 1) (h : 2 ≤ b₀) (hr : 1 ≤ r)
    (ht : (n:ℝ)*d = b₀^8/2) (hf : Continuous F) (HF : ∀ k, |F k - bonus d n k| ≤ ε) :
    |charge (b₀^8) r F + b₀^8*Q*gap (r*b₀^8)| ≤
      100000000/(r^2*b₀^13) + (dust (b₀^8/2) d + ε) := by
  have he : gap (r*b₀^8) = mean (fun k => axialCost k * spectral (r*b₀^8) k) := by
    simp only [gap,heat,Dyson.Cubic.fourier,mode_zero,mode_e₁,one_mul,axialCost,sub_mul]
    rw [mean_sub (by fun_prop) (by fun_prop)]
  have hi := mean_abs (intCube (by fun_prop)) (intCube (by fun_prop))
    (Eventually.of_forall (fun k => weigh_point hd hs (by linarith : 1 ≤ b₀) hr ht (F:=F) (HF k)))
  rw [mean_add (by fun_prop) (by fun_prop),mean_scale,mean_add (by fun_prop) (by fun_prop),
    mean_scale,mean_const] at hi
  rw [he];apply hi.trans
  have hm := decay h hr
  simp only [heat,Dyson.Cubic.fourier,mode_zero,one_mul] at hm
  exact add_le_add hm le_rfl

end Dyson.Collision
