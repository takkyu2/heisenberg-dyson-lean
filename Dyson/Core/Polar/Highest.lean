module
public import Dyson.Core.Polar.Fixed

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}

abbrev outward : Filter (ℝ × ℕ) := (atTop : Filter ℝ).curry (atTop : Filter ℕ)

theorem volume_first {g : ℝ × ℕ → ℝ} {a : ℝ}
    (h : ∀ c : ℝ, 0 < c → Tendsto (fun k => g (c,k)) atTop (𝓝 a)) :
    Tendsto g outward (𝓝 a) := by
  apply tendsto_def.mpr
  intro u hu
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  exact h c hc hu

theorem restrict_limit {g : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun p : ℝ × ℕ => g p.2) outward (𝓝 a)) : Tendsto g atTop (𝓝 a) := by
  refine tendsto_def.mpr fun u hu => ?_
  obtain ⟨c,hc⟩ := (eventually_curry_iff.mp (tendsto_def.mp h u hu)).exists
  exact hc

theorem replacement (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) :
    Tendsto (fun p : ℝ × ℕ => tilt (side p.2) s p.1 (kZ (side p.2) s) -
      tilt (side p.2) s p.1 (high (side p.2) s)) outward (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop (16*(60*s+2)/(m s*(ε/2))),eventually_gt_atTop (0:ℝ)]
    with c h₁ hc
  have ht := (load_far hs he (half_pos hm)).const_mul (2 * cap s c)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (half_pos hε),load_eventually hs he hm hc]
    with k hk hh
  rw [Real.dist_eq,sub_zero]
  apply (high_estimate _ hs hm hc).trans_lt
  have hu : 16/(m s*c)*(60*s+2) ≤ ε/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : 0 < m s*(ε/2))).mp h₁]
  exact (add_lt_add_of_le_of_lt ((mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 16/(m s*c))).trans hu) hk).trans_eq (add_halves _)

theorem highest (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) :
    Tendsto (fun p : ℝ × ℕ => Rz (side p.2) 1 s p.1 - B (side p.2) s) outward (𝓝 0) := by
  have hz := volume_first
    (g := fun p => Rz (side p.2) 1 s p.1 - tilt (side p.2) s p.1 (kZ (side p.2) s))
    (fun _ => z_close hs he hm)
  have hb := volume_first
    (g := fun p => tilt (side p.2) s p.1 (high (side p.2) s) - B (side p.2) s)
    (fun _ => high_close hs he hm)
  simpa only [zero_add,sub_add_sub_cancel] using (hz.add (replacement hs he hm)).add hb

theorem sum_limit (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) :
    Tendsto (fun p : ℝ × ℕ =>
      Rz (side p.2) 1 s p.1 + 2*Ry (side p.2) 1 s p.1 - 3*A (side p.2) 1 s)
      outward (𝓝 0) := volume_first fun _ => three_axes hs he hm

def Longitudinal (s : ℝ) := Tendsto (fun p : ℝ × ℕ => Rz (side p.2) 1 s p.1) outward (𝓝 0)

theorem transfer (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hz : Longitudinal s) :
    Tendsto (fun k => B (side k) s) atTop (𝓝 0) ∧
    Tendsto (fun p : ℝ × ℕ => Ry (side p.2) 1 s p.1 - 3/2 * A (side p.2) 1 s)
      outward (𝓝 0) := by
  unfold Longitudinal at hz
  constructor
  · apply restrict_limit
    simpa only [sub_zero,sub_sub_cancel] using hz.sub (highest hs he hm)
  have ht := ((sum_limit hs he hm).sub hz).div_const 2
  rw [sub_zero,zero_div] at ht
  exact ht.congr fun p => by ring

end Dyson.Core.Polar
