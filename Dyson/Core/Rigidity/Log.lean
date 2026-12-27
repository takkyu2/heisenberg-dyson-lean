module
public import Dyson.Core.Rigidity.Select

@[expose] public section
noncomputable section
namespace Dyson.Core.Rigidity
open Finset Matrix Filter Topology Metric Set InnerProductSpace
open scoped Classical

variable {z w : ℂ} {q R r u v a b t ε C D T : ℝ} {f g : ℂ → ℂ}
open Real
variable {Ω : Type} [Fintype Ω] {X : Ω → ℂ → ℂ}

def ulog (f : ℂ → ℂ) (z : ℂ) := log ‖f z‖

theorem lower_log (hf : Differentiable ℂ f) (h₀ : f 0 ≠ 0) (hz : f z ≠ 0) (hw : f w ≠ 0)
    (hr : 0 < r) (hu : r < R) (hd : ‖z‖ < r)
    (he : exp b * area f R ≤ ‖f 0‖*‖f w‖) :
    b + 2*ulog f z ≤ log (R/(R-r)) + ulog f 0 + ulog f w := by
  have hp := hr.trans hu
  have hx : 0 < R/(R-r) := div_pos hp (sub_pos.mpr hu)
  have hk := mul_le_mul_of_nonneg_left (inside hf hr hu hd) (exp_pos b).le
  rw [mul_left_comm] at hk
  have h := hk.trans (mul_le_mul_of_nonneg_left he hx.le)
  have hi := log_le_log (mul_pos (exp_pos b) (pow_pos (norm_pos_iff.mpr hz) 2)) h
  rw [log_mul (exp_pos _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)),
    log_exp,log_pow,log_mul hx.ne' (mul_ne_zero (norm_ne_zero_iff.mpr h₀)
      (norm_ne_zero_iff.mpr hw)),log_mul (norm_ne_zero_iff.mpr h₀)
      (norm_ne_zero_iff.mpr hw)] at hi
  norm_num only [Nat.cast_ofNat] at hi
  rw [add_assoc]
  exact hi

theorem point_log (h₀ : f 0 ≠ 0) (hw : f w ≠ 0) (he : exp b * ‖f w‖^2 ≤ ‖f 0‖*‖f w‖) :
    b + ulog f w ≤ ulog f 0 := by
  rw [sq,← mul_assoc] at he
  have hi := log_le_log (mul_pos (exp_pos b) (norm_pos_iff.mpr hw))
    ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw)).mp he)
  rwa [log_mul (exp_pos _).ne' (norm_ne_zero_iff.mpr hw),log_exp] at hi

theorem control_log [Nonempty Ω] (hR : 1 < r) (hr : r < R) (hw : ‖w‖ < r)
    (hX : Data X w R (4*v) (8*T) (2*a+2*v) (a-5*v))
    (hv : log 3 ≤ v) (hk : log (R/(R-r)) ≤ v) (ht : v ≤ T) :
    ∃ g : ℂ → ℝ, HarmonicOnNhd g (ball 0 r) ∧
      (∀ z, ‖z‖ < r → g z - g 0 ≤ 12*T) ∧
      (∀ z, ‖z‖ < 1/2 → g z - g 0 ≤ 10*v) ∧
      a-11*v ≤ g w - g 0 := by
  have hpos : 0 < R := by linarith
  obtain ⟨i,he⟩ := select hX hpos hv
  have hf := hX.diff i
  have hn : ∀ z, ‖z‖ < r → X i z ≠ 0 := fun z hz => hX.free i z (hz.trans hr)
  have h₀ := hn 0 (by rw [norm_zero]; linarith)
  have hj := hn w hw
  obtain ⟨h₁,h₂,h₃⟩ := budgets hf.continuous hpos he
  have hb := point_log h₀ hj h₃
  have h2 : log (1/(1-1/2)) ≤ v := (log_le_log (by norm_num) (by norm_num : (1:ℝ)/(1-1/2) ≤ 3)).trans hv
  have hv' : 0 ≤ v := le_trans (log_nonneg (by norm_num)) hv
  have hs (z : ℂ) (hz : ‖z‖ < 1/2) := lower_log hf h₀ (hn z (by linarith)) hj
    (by norm_num) (by norm_num) hz h₁
  refine ⟨ulog (X i),fun z hz => ((hf.analyticAt z).harmonicAt_log_norm
      (hn z (mem_ball_zero_iff.mp hz))),?_,?_,?_⟩
  · intro z hz
    have he' := lower_log hf h₀ (hn z hz) hj (by linarith) hr hz h₂
    linarith only [he',hb,hk,ht,hv']
  · intro z hz
    linarith only [hs z hz,hb,h2,hv']
  · linarith only [hs 0 (by norm_num),h2]

end Dyson.Core.Rigidity
