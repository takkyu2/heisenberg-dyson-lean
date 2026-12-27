module
public import Dyson.Core.Windows.Width

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

open NormedSpace

theorem pressure_diff (L : ℕ) [NeZero L] (s h : ℝ) :
    logZ (torusOp L s h) - logZ (torusOp L s 0) = phiL L s h * (L:ℝ)^3 := by
  rw [phiL, Dyson.Core.density, Dyson.Core.density, ← sub_div,div_mul_cancel₀ _ (volume_pos L).ne']

theorem operator_diff (L : ℕ) [NeZero L] (s h : ℝ) :
    torusOp L s h - torusOp L s 0 = (h:ℂ) • Mz (Site L) := by simp [torusOp,exponentOp]

def hot (L : ℕ) [NeZero L] (s h : ℝ) := exp (torusOp L s h)

theorem hot_state (L : ℕ) [NeZero L] (s h : ℝ) : State (hot L s h) :=
  thermal (torusOp_hermitian _ _ _)

theorem slope (hh : 0 < h) (he : (m s-ε)*h ≤ phiL L s h) :
    (m s-ε)*(L:ℝ)^3 ≤ avg (hot L s h) (Mz (Site L)) := by
  have ht := tangent (torusOp_hermitian L s h) (torusOp_hermitian L s 0)
  rw [← neg_sub (torusOp L s h),operator_diff,map_neg,avg_smul] at ht
  apply le_of_mul_le_mul_left _ hh
  unfold hot
  linarith [pressure_diff L s h,mul_le_mul_of_nonneg_right he (volume_pos L).le]

theorem thermal_xy (hs : 0 ≤ s) (hh : 0 < h) (he : (m s-ε)*h ≤ phiL L s h)
    (hε : 0 < ε) (ht : Tight s ε B) (hl : B^2 ≤ L) (hu : h*B ≤ 1) :
    avg (hot L s h) (transverse B L) ≤ 2*ε*(L:ℝ)^3 := by
  have hx := scatter_sq (hot_state L s h) axis_z B
  rw [copies_sz] at hx
  have hz : (m s^2-ε)*(L:ℝ)^3 ≤ avg (hot L s h) (scatter B sz L) := by
    apply le_of_mul_le_mul_left _ (volume_pos L)
    have hv := volume_pos L
    have hm := m_range hs
    have hw : 0 ≤ m s * (L:ℝ)^3 := mul_nonneg hm.1 hv.le
    nlinarith only [hx,
      sq_nonneg (avg (hot L s h) (Mz (Site L))-m s*(L:ℝ)^3),
      mul_le_mul_of_nonneg_left (slope hh he) hw,
      mul_le_mul_of_nonneg_right hm.2 (show 0 ≤ ε*((L:ℝ)^3)^2 by positivity)]
  unfold hot at *
  linarith [thermal_sum ht hl hh.le hu]

theorem slopes (hs : 0 ≤ s) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, (m s-ε)*h ≤ phiL (side n) s h := by
  filter_upwards [self_mem_nhdsWithin,(m_slope hs).eventually (eventually_gt_nhds
    (show m s-ε < m s by linarith))] with h (hh : 0 < h) he
  exact ((phi_limit s h).eventually (eventually_gt_nhds ((lt_div_iff₀ hh).mp he))).mono
    (fun _ hx => le_of_lt hx)

end Dyson.Core.Windows
