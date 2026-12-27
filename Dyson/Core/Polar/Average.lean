module
public import Dyson.Core.Polar.Tilt

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}

theorem shape_close (hm : 0 < m s) (hc : 0 < c) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y, |x-m s| ≤ δ → |y| ≤ δ →
      |shape c x y / shape c (m s) 0 - 1| ≤ ε := by
  let f (a : ℝ × ℝ) := shape c a.1 a.2 / shape c (m s) 0
  have h₀ : ContinuousAt f (m s,0) := by
    apply ContinuousAt.div_const
    unfold shape
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (show 2*m s+0 ≠ 0 by positivity)
  obtain ⟨δ,hd,ht⟩ := Metric.continuousAt_iff.mp h₀ ε he
  refine ⟨δ/2,half_pos hd,fun x y hx hy => ?_⟩
  have hw : dist (x,y) (m s,(0:ℝ)) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,sub_zero]
    constructor <;> linarith
  simpa only [Real.dist_eq,f,div_self (shape_pos hm hc).ne'] using (ht hw).le

def dom (L : ℕ) [NeZero L] (s : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∀ r q, |f r q| ≤ 3*load L s r q

theorem load_pos (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r : ℝ) : 0 ≤ group L (load L s) r :=
  sum_nonneg fun q _ => load_nonneg L hs r q

theorem dominate {f : ℝ → ℝ → ℝ} (hf : dom L s f) {u : ℝ → ℝ}
    (hu : ∀ q ∈ levels L, |u q| ≤ x) (r : ℝ) :
    |group L (fun r q => u q * f r q) r| ≤ x*3*group L (load L s) r := by
  rw [group,group,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun q hq => ?_
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (hu q hq) (hf _ _) (abs_nonneg _) ((abs_nonneg _).trans (hu q hq))

theorem tilt_close (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hc : 0 < c)
    (f : (L : ℕ) → [NeZero L] → ℝ → ℝ → ℝ) (hf : ∀ (L : ℕ) [NeZero L], Flat L s (f L))
    (hd : ∀ (L : ℕ) [NeZero L], dom L s (f L)) :
    Tendsto (fun k => tilt (side k) s c (f (side k)) - total (side k) (f (side k)))
      atTop (𝓝 0) := by

  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε/(6*(60*s+1))
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨η,hη,hclose⟩ := shape_close hm hc hd'
  have ht := (load_far hs he hη).const_mul ((cap s c+1)*3)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (half_pos hε),
    volume_top.inv_tendsto_atTop.eventually_le_const hη] with k hk hv
  let L := side k
  rw [Real.dist_eq,sub_zero,tilt,total,total,← Finset.sum_sub_distrib]
  let g := fun r q => tilter L s c q * f L r q
  have hstep (r : ℝ) :
      |group L g r - group L (f L) r| ≤ d*3*group L (load L s) r +
        if η < |radius r/(L:ℝ)^3-m s| then (cap s c+1)*3*group L (load L s) r else 0 := by
    split
    next h =>
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (load_pos _ hs _))
      have hu (q : ℝ) (hq : q ∈ levels L) : |tilter L s c q - 1| ≤ cap s c+1 :=
        (abs_sub _ _).trans (by rw [abs_of_pos (factor_pos _ hm hc _),abs_one]
                                exact add_le_add_left (factor_bound hm hc hq) _)
      simpa only [group,g,sub_mul,one_mul,sum_sub_distrib] using
        dominate (hd L) hu r
    next h =>
      have hy : |1/(L:ℝ)^3| ≤ η := by rw [abs_of_pos (one_div_pos.mpr (volume_pos L)),one_div]; exact hv
      have hh := hclose _ _ (le_of_not_gt h) hy
      unfold g
      rw [(hf L).tilted,← sub_one_mul,abs_mul,add_zero,mul_assoc]
      exact mul_le_mul hh (by
        simpa only [one_mul] using dominate (hd L)
          (u := fun _ => 1) (x := 1) (fun _ _ => by norm_num) r) (abs_nonneg _) hd'.le
  apply (abs_sum_le_sum_abs _ _).trans_lt
  apply (sum_le_sum fun r (_ : r ∈ radiiSq (Site L)) => hstep r).trans_lt
  rw [sum_add_distrib,← Finset.mul_sum,← sum_filter,← Finset.mul_sum]
  have hL : 3 ≤ L := le_trans (by decide : 3 ≤ 4) (side_ge _)
  have h₁ := mul_le_mul_of_nonneg_left (load_total hL hs) (by positivity : 0 ≤ d*3)
  have heq : d*3*(60*s+1) = ε/2 := by unfold d; field_simp; ring
  rw [heq] at h₁
  exact (add_lt_add_of_le_of_lt h₁ hk).trans_eq (add_halves _)

end Dyson.Core.Polar
