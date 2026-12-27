module
public import Mathlib

@[expose] public section
noncomputable section
namespace Dyson.Core.Rigidity
open Finset Matrix Filter Topology Metric Set InnerProductSpace Complex
open scoped Classical

variable {z w : ℂ} {q R r u v a b t ε C D T : ℝ} {f g : ℂ → ℂ}

def ringSet (r R : ℝ) := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

theorem ring_closed (r R : ℝ) : IsClosed (ringSet r R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem edges (hz : z ∈ frontier (ringSet r R)) : ‖z‖ = r ∨ ‖z‖ = R := by
  obtain ⟨ha,hb⟩ := hz
  rw [(ring_closed _ _).closure_eq] at ha
  rcases ha.1.eq_or_lt with h|h
  · exact Or.inl h.symm
  rcases ha.2.eq_or_lt with k|k
  · exact Or.inr k
  exact False.elim (hb (mem_interior_iff_mem_nhds.mpr
    (inter_mem (continuous_norm.continuousAt.eventually (eventually_ge_nhds h))
      (continuous_norm.continuousAt.eventually (eventually_le_nhds k)))))

theorem propagate (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ringSet r R)) (n : ℕ)
    (hi : ∀ z, ‖z‖ = r → ‖f z‖ ≤ C * r^n) (ho : ∀ z, ‖z‖ = R → ‖f z‖ ≤ C * R^n)
    (hz : z ∈ ringSet r R) : ‖f z‖ ≤ C * ‖z‖^n := by
  let F (w : ℂ) := f w / w^n
  have hp (w : ℂ) (hw : w ∈ ringSet r R) : 0 < ‖w‖ := lt_of_lt_of_le hr hw.1
  have hd : DifferentiableOn ℂ F (ringSet r R) := hf.div (differentiableOn_id.pow _)
    (fun w hw => pow_ne_zero _ (norm_pos_iff.mp (hp w hw)))
  have hu : DiffContOnCl ℂ F (ringSet r R) :=
    ⟨hd,by rw [(ring_closed _ _).closure_eq]; exact hd.continuousOn⟩
  have hB : Bornology.IsBounded (ringSet r R) :=
    (isBounded_closedBall (x := (0:ℂ)) (r := R)).subset fun w hw =>
      mem_closedBall_zero_iff.mpr hw.2
  have he : ∀ w ∈ frontier (ringSet r R), ‖F w‖ ≤ C := by
    intro w hw
    have hm := (ring_closed _ _).frontier_subset hw
    rw [show F w = f w / w^n from rfl,norm_div,norm_pow,div_le_iff₀ (pow_pos (hp w hm) n)]
    rcases edges hw with h|h
    · rw [h]; exact hi w h
    · rw [h]; exact ho w h
  have hx := Complex.norm_le_of_forall_mem_frontier_norm_le hB hu he (subset_closure hz)
  rwa [show F z = f z / z^n from rfl,norm_div,norm_pow,div_le_iff₀ (pow_pos (hp z hz) n)] at hx

theorem control (hM : 0 < C) (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hu : ∀ z, ‖z‖ < R → (f z).re - (f 0).re ≤ C)
    (hz : ‖z‖ < R) :
    ‖f z - f 0‖ ≤ 2 * C * ‖z‖ / (R-‖z‖) := by
  refine Complex.borelCaratheodory_zero (f := fun w => f w-f 0) hM
    (hf.differentiableOn.sub (differentiableOn_const _)) ?_ hR
    (mem_ball_zero_iff.mpr hz) (sub_self _)
  intro w hw
  change (f w - f 0).re ≤ C
  rw [Complex.sub_re]; exact hu _ (mem_ball_zero_iff.mp hw)

theorem powers (hq : 1 ≤ q) (hu : q < R) (hR : R < r) (hC : 0 < C) (ha : 0 < a) :
    ∃ ε > 0, ∀ g : ℂ → ℝ, HarmonicOnNhd g (ball 0 r) →
      (∀ z, ‖z‖ < r → g z - g 0 ≤ C) →
      (∀ z, ‖z‖ < 1/2 → g z - g 0 ≤ ε) →
      ∀ z, ‖z‖ = q → g z - g 0 ≤ a := by
  let D := 2*C*R/(r-R)
  have hRp : 0 < R := by linarith
  have hD : 0 < D := div_pos (by positivity) (sub_pos.mpr hR)
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ q/R by positivity) ((div_lt_one hRp).mpr hu)).const_mul D
  obtain ⟨n,hn⟩ := (hp.eventually_le_const (show D*0 < a by simpa)).exists
  let K := D/R^n
  have hK : 0 < K := by unfold K; positivity
  let ε := K*(1/4)^n/2
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  intro g hg hc he z hz
  obtain ⟨F,hf,hr⟩ := hg.exists_analyticOnNhd_ball_re_eq
  have her (w : ℂ) (hw : ‖w‖ < r) : (F w).re - (F 0).re = g w-g 0 :=
    congrArg₂ (· - ·) (hr (mem_ball_zero_iff.mpr hw)) (hr (mem_ball_self (by linarith)))
  have hsub : ringSet (1/4) R ⊆ ball (0:ℂ) r :=
    fun w hw => mem_ball_zero_iff.mpr (hw.2.trans_lt hR)
  have hb : ‖F z - F 0‖ ≤ K*‖z‖^n := by
    apply propagate (f := fun w => F w - F 0) (by norm_num : (0:ℝ)<1/4)
      ((hf.differentiableOn.mono hsub).sub (differentiableOn_const _)) n _ _
      (show z ∈ ringSet (1/4) R from ⟨by linarith,by linarith⟩)
    · intro w hw
      have hs : ball (0:ℂ) (1/2) ⊆ ball 0 r := ball_subset_ball (by linarith)
      refine (control hε (by norm_num) (hf.mono hs) (fun v hv =>
        (her v (by linarith)).le.trans (he v hv)) (by rw [hw]; norm_num)).trans ?_
      rw [hw]; unfold ε; apply le_of_eq; ring
    · intro w hw
      refine (control hC (by linarith) hf (fun v hv => (her v hv).le.trans (hc v hv))
        (hw.trans_lt hR)).trans_eq ?_
      rw [hw,show K = D/R^n from rfl,div_mul_cancel₀ _ (pow_pos hRp n).ne']
  rw [← her z (by linarith),← Complex.sub_re]
  refine (Complex.re_le_norm _).trans (hb.trans ?_)
  rw [hz]
  rw [div_pow] at hn
  unfold K
  convert hn using 1
  ring

end Dyson.Core.Rigidity
