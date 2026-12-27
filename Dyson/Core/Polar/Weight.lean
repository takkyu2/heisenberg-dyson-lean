module
public import Dyson.Core.Polar.Equations

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}

theorem near_bound (hs : 0 ≤ s) (hm : 0 < m s) (hc : 0 < c)
    (hr : |radius r/(L:ℝ)^3-m s| ≤ m s/2) :
    |group L (fun r q => tilter L s c q * kZ L s r q) r -
      group L (fun r q => tilter L s c q * high L s r q) r| ≤
      16/(m s*c)*group L (fun r q => tilter L s c q * load L s r q) r := by
  have hj : m s * (L:ℝ)^3 /2 ≤ radius r := by
    have hh := (le_div_iff₀ (volume_pos L)).mp (show m s/2 ≤ radius r/(L:ℝ)^3 by
      linarith [(abs_le.mp hr).1])
    linarith
  have h₁ (q : ℝ) : m s*(L:ℝ)^3 * |kZ L s r q-high L s r q| ≤
      16*((radius r-q)*load L s r q) := by
    by_cases hn : joint L s r q = 0
    · simp [high,hn,load,(k_zero hs hn).1,(k_zero hs hn).2.2]
    linarith [high_difference hs hn,mul_le_mul_of_nonneg_right hj
      (abs_nonneg (kZ L s r q - high L s r q))]
  have h₂ (q : ℝ) :
      (m s*c)* |tilter L s c q * kZ L s r q - tilter L s c q * high L s r q| ≤
      16*scale L s c*(c/(L:ℝ)^3)*((Real.exp (c/(L:ℝ)^3*q)*(radius r-q))*load L s r q) := by
    rw [← mul_sub,abs_mul,abs_of_pos (factor_pos L hm hc q)]
    have he := mul_le_mul_of_nonneg_left (h₁ q) (mul_nonneg
      (factor_pos L hm hc q).le (div_pos hc (volume_pos L)).le)
    have hv := volume_pos L
    have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    unfold tilter at *
    convert he using 1 <;> field_simp
  unfold group
  rw [← sum_sub_distrib,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (m s*c)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ m s*c)).trans
  rw [Finset.mul_sum]
  apply (sum_le_sum fun q _ => h₂ q).trans
  rw [← Finset.mul_sum,mul_assoc (16*scale _ _ _)]
  have h₃ := (load_flat L hs).gap r (c/(L:ℝ)^3) (load_nonneg L hs r)
  apply (mul_le_mul_of_nonneg_left h₃
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (scale_pos L hm hc).le)).trans
  exact le_of_eq (by simp only [tilter,mul_assoc,Finset.mul_sum])

theorem high_estimate (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hm : 0 < m s) (hc : 0 < c) :
    |tilt L s c (kZ L s)-tilt L s c (high L s)| ≤
      16/(m s*c)*tilt L s c (load L s) +
      2*cap s c*(∑ r ∈ far L s (m s/2), group L (load L s) r) := by
  rw [tilt,tilt,tilt,total,total,total,far,Finset.mul_sum,Finset.mul_sum,sum_filter,
    ← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun r _ => ?_
  split
  next he =>
    have hl : 0 ≤ group L (fun r q => tilter L s c q * load L s r q) r :=
      sum_nonneg fun q _ => mul_nonneg (factor_pos L hm hc q).le (load_nonneg _ hs _ _)
    apply le_add_of_nonneg_of_le (by positivity)
    unfold group
    rw [Finset.mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun q hq => ?_
    rw [← mul_sub,abs_mul,abs_of_pos (factor_pos _ hm hc _),mul_comm 2,mul_assoc]
    refine mul_le_mul (factor_bound hm hc hq) ((abs_sub _ _).trans ?_) (abs_nonneg _) (cap_pos hm hc).le
    rw [two_mul]
    exact add_le_add (load_bounds L hs _ _).2.1 (high_bound L hs _ _)
  next he =>
    rw [add_zero]
    exact near_bound hs hm hc (le_of_not_gt he)

theorem dom_of_le {f : ℝ → ℝ → ℝ} (h : ∀ r q, |f r q| ≤ load L s r q) : dom L s f :=
  fun r q => by linarith [h r q,abs_nonneg (f r q)]

theorem tilt_J (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hc : 0 < c) :
    Tendsto (fun k => tilt (side k) s c (joint (side k) s)) atTop (𝓝 1) := by
  have ht := tilt_close hs he hm hc (fun L => joint L s) (fun L _ => joint_flat _ s)
    (fun L _ => dom_of_le fun r q => by
      rw [abs_of_nonneg (joint_nonneg _ _ _ _)]; exact (load_bounds _ hs _ _).1)
  simpa only [total_joint,sub_add_cancel,zero_add] using ht.add_const 1

theorem load_eventually (hs : 0 ≤ s) (he : Sharp s) (hm : 0 < m s) (hc : 0 < c) :
    ∀ᶠ k in atTop, tilt (side k) s c (load (side k) s) ≤ 60*s+2 := by
  have ht := tilt_close hs he hm hc (fun L => load L s) (fun L _ => load_flat _ hs)
    (fun L _ => dom_of_le fun r q => le_of_eq (abs_of_nonneg (load_nonneg _ hs _ _)))
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1)] with k hk
  linarith [load_total (le_trans (by decide : 3 ≤ 4) (side_ge k)) hs]

end Dyson.Core.Polar
