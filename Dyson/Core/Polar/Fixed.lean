module
public import Dyson.Core.Polar.Weight

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}


theorem tilt_upper (hs : 0 ≤ s) (hm : 0 < m s) (hc : 0 < c)
    {f : ℝ → ℝ → ℝ} (hf : ∀ r q, f r q ≤ 12*s*joint L s r q)
    (hy : tilt L s c f = tilt L s c (joint L s) * y) : y ≤ 12*s := by
  have hp : 0 < tilt L s c (joint L s) := by
    rw [tilt_joint L hs]
    exact mul_pos (scale_pos _ hm hc) (div_pos (fieldZ_positive hs _) (fieldZ_positive hs _))
  rw [← mul_le_mul_iff_right₀ hp,← hy,mul_comm _ (12*s),tilt,tilt,total,total,Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [group,group,Finset.mul_sum]
  exact sum_le_sum fun q _ => (mul_le_mul_of_nonneg_left (hf r q)
    (factor_pos L hm hc q).le).trans_eq (mul_left_comm _ _ _)

theorem Rz_bound (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hm : 0 < m s) (hc : 0 < c) :
    Rz L 1 s c ≤ 12*s := tilt_upper hs hm hc (kZ_le L hs) (tilt_Rz L hs c)

theorem Ry_bound (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hm : 0 < m s) (hc : 0 < c) :
    Ry L 1 s c ≤ 12*s := tilt_upper hs hm hc (kY_le L hs) (tilt_Ry L hs c)

theorem normalize_error (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hc : 0 < c)
    (f : (L : ℕ) → [NeZero L] → ℝ) (hf : ∀ (L : ℕ) [NeZero L], 0 ≤ f L ∧ f L ≤ 36*s) :
    Tendsto (fun k => f (side k) - tilt (side k) s c (joint (side k) s) * f (side k))
      atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub (tilt_J hs he hm hc)).abs.mul_const (36*s)
  simp only [sub_self,abs_zero,zero_mul] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => abs_nonneg _)
  intro k
  dsimp only
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (hf (side k)).1]
  exact mul_le_mul_of_nonneg_left (hf _).2 (abs_nonneg _)

theorem three_axes (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hc : 0 < c) :
    Tendsto (fun k => Rz (side k) 1 s c + 2*Ry (side k) 1 s c - 3*A (side k) 1 s)
      atTop (𝓝 0) := by
  have ht := tilt_close hs he hm hc (fun L => kS L s) (fun L _ => kS_flat _ hs)
    (fun L _ r q => (load_bounds L hs r q).2.2.2)
  have hf := normalize_error hs he hm hc (fun L => Rz L 1 s c + 2*Ry L 1 s c)
    (fun L _ => by
      constructor
      · linarith [Rz_nonneg L zero_le_one hs c,Ry_nonneg L zero_le_one hs hc.le]
      linarith [Rz_bound L hs hm hc,Ry_bound L hs hm hc])
  have hu := hf.add ht
  rw [add_zero] at hu
  refine hu.congr fun k => ?_
  rw [tilt_R (side k) hs,kS_total (le_trans (by decide : 3 ≤ 4) (side_ge k)) hs]
  ring

theorem high_close (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hc : 0 < c) :
    Tendsto (fun k => tilt (side k) s c (high (side k) s) - B (side k) s)
      atTop (𝓝 0) := by
  have ht := tilt_close hs he hm hc (fun L => high L s) (fun L _ => high_flat _ s)
    (fun L _ => dom_of_le (high_bound L hs))
  simpa only [high_total _ hs] using ht

theorem z_close (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hc : 0 < c) :
    Tendsto (fun k => Rz (side k) 1 s c - tilt (side k) s c (kZ (side k) s))
      atTop (𝓝 0) := by
  simp only [tilt_Rz _ hs]
  exact normalize_error hs he hm hc (fun L => Rz L 1 s c) (fun L _ =>
    ⟨Rz_nonneg L zero_le_one hs c,by linarith [Rz_bound L hs hm hc]⟩)

end Dyson.Core.Polar
