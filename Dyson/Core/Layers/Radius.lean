module
public import Dyson.Core.Layers.Multiplicity
public import Dyson.Core.Dilute.Positive

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate
open scoped Matrix.Norms.Operator

def radiusTail (L : ℕ) [NeZero L] (s d : ℝ) :=
  ∑ r ∈ radiiSq (Site L),
    if d < |radius r / (L:ℝ)^3 - m s| then spinSquaredLaw L s r else 0

theorem split_tail (L : ℕ) [NeZero L] (s d : ℝ) :
    radiusTail L s d ≤ low L s d + radiusUpper L s d := by
  rw [radiusTail,low,radiusUpper,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have hn := sphere_weight_nonneg L s r
  split
  next he =>
    rcases lt_abs.mp he with h|h
    · have hg := (lt_div_iff₀ (volume_pos L)).mp (show m s+d < radius r/(L:ℝ)^3 by linarith)
      rw [ite_eq_left hg]
      split <;> linarith
    · have hg := (div_le_iff₀ (volume_pos L)).mp (show radius r/(L:ℝ)^3 ≤ m s-d by linarith)
      rw [ite_eq_left hg]
      split <;> linarith
  next => split_ifs <;> linarith

def Sharp (s : ℝ) := ∀ d > 0, ∃ C > 0, ∃ c > 0,
  ∀ᶠ k in atTop, radiusTail (side k) s d ≤ C*Real.exp (-c*(side k:ℝ))

theorem sharp (hs : 0 < s) (hm : 0 < m s) (hc : Uniform s) (hsp : Boxes.Spatial s) :
    Sharp s := by
  intro d hd
  obtain ⟨a,ha,he⟩ := exclude hs hm hc hsp hd
  obtain ⟨D,hD,b,hb,hu⟩ := radius_upper hs.le hd
  let C := (1+1/(a/12))^6
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C+D,add_pos hC hD,min (a/2) b,by positivity,?_⟩
  filter_upwards [he,hu] with k hk hh
  rw [add_mul]
  apply (split_tail (side k) s d).trans
  have hx : (1:ℝ) ≤ side k := by exact_mod_cast (show 1 ≤ side k by have := side_ge k; omega)
  have hl : (side k:ℝ) ≤ (side k:ℝ)^3 := le_self_pow₀ hx (by decide)
  refine add_le_add (((low_bound k hk).trans (absorb_six ha (by positivity))).trans ?_)
    (hh.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (by positivity))
  · apply mul_le_mul_of_nonneg_left _ hD.le
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul (min_le_right _ _) hl (by positivity) hb.le

theorem radius : ∀ᶠ s : ℝ in atTop, 0 < m s ∧ Sharp s := by
  filter_upwards [eventually_gt_atTop (0:ℝ),Dilute.spontaneous,MeasureSpin.F,
    Boxes.spatial_eventually] with s hs hm hf hb
  exact ⟨hm.1,sharp hs hm.1 hf hb⟩

end Dyson.Core.Layers
