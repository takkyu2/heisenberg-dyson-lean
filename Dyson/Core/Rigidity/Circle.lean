module
public import Dyson.Core.Rigidity.Annulus

@[expose] public section
noncomputable section
namespace Dyson.Core.Rigidity
open Finset Matrix Filter Topology Metric Set InnerProductSpace
open scoped Classical

variable {z w : ℂ} {q R r u v a b t ε C D T : ℝ} {f g : ℂ → ℂ}
open Real
variable {Ω : Type} [Fintype Ω] {X : Ω → ℂ → ℂ}

def area (f : ℂ → ℂ) (R : ℝ) := circleAverage (fun z => ‖f z‖^2) 0 R

theorem area_nonneg (hf : Continuous f) (hR : 0 ≤ R) : 0 ≤ area f R := by
  rw [← circleAverage_const (0:ℝ) (0:ℂ) R]
  exact circleAverage_mono (continuousOn_const.circleIntegrable hR)
    ((hf.norm.pow 2).continuousOn.circleIntegrable hR) (fun _ _ => sq_nonneg _)

theorem area_sum (hf : ∀ i, Continuous (X i)) (hR : 0 ≤ R)
    (hu : ∀ z, ‖z‖ = R → ∑ i, ‖X i z‖^2 ≤ C) :
    ∑ i, area (X i) R ≤ C := by
  let U (i : Ω) (z : ℂ) := ‖X i z‖^2
  have hc (i : Ω) : Continuous (U i) := (hf i).norm.pow 2
  have hi (i : Ω) (_ : i ∈ Finset.univ) := (hc i).continuousOn.circleIntegrable hR (c := 0)
  unfold area
  rw [← circleAverage_sum hi,← circleAverage_const C (0:ℂ) R]
  apply circleAverage_mono _ (continuousOn_const.circleIntegrable hR)
  · intro z hz
    rw [Finset.sum_apply]
    rw [abs_of_nonneg hR,mem_sphere,dist_zero_right] at hz
    exact hu z hz
  · rw [show (∑ i, U i) = fun z => ∑ i, U i z by ext; rw [Finset.sum_apply]]
    exact (continuous_finsetSum _ fun i _ => hc i).continuousOn.circleIntegrable hR

theorem inside (hf : Differentiable ℂ f) (hr : 0 < r) (hu : r < R) (hw : ‖w‖ < r) :
    ‖f w‖^2 ≤ (R/(R-r))*area f R := by
  have hp := hr.trans hu
  let F (z : ℂ) := ((z-0)/(z-w)) • (f z)^2
  have he : circleAverage F 0 R = f w^2 := by
    apply circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable countable_empty
      ((hf.pow 2).continuous.continuousOn) (fun z _ => (hf.pow 2) z)
    rw [mem_ball_zero_iff,abs_of_pos hp]; exact hw.trans hu
  have hd : ContinuousOn F (sphere 0 R) := by
    refine ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) ?_).smul ((hf.pow 2).continuous.continuousOn)
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    exact sub_ne_zero.mpr (fun h => by change z = w at h; subst z; linarith)
  have ha : (R/(R-r))*area f R = circleAverage (fun z => (R/(R-r))*‖f z‖^2) 0 R := by
    exact (circleAverage_fun_smul (a := R/(R-r)) (c := 0) (R := R) (f := fun z => ‖f z‖^2)).symm
  rw [ha,← norm_pow,← he]
  refine norm_circleAverage_le_circleAverage_norm.trans
    (circleAverage_mono (hd.norm.circleIntegrable hp.le)
      ((continuous_const.mul (hf.continuous.norm.pow 2)).continuousOn.circleIntegrable hp.le) ?_)
  intro z hz
  rw [abs_of_pos hp,mem_sphere,dist_zero_right] at hz
  simp only [F,sub_zero,norm_smul,norm_div,norm_pow,hz]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hp.le (by linarith)
    (by linarith [norm_sub_norm_le z w])) (sq_nonneg _)

end Dyson.Core.Rigidity
