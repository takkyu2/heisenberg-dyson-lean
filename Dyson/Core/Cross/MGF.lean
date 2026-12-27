module
public import Dyson.Core.Cross.Tail

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}

theorem Df_bound (hf : ∀ x, |f x| ≤ 1) (σ : Spin (Site L)) :
    |Df f σ| ≤ (L:ℝ)^3 := by
  rw [Df,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,charge_abs,mul_one]
  apply (sum_le_sum (s := univ) fun x _ => hf x).trans
  simp; linarith [volume_pos L]

theorem scalar (hs : 0 ≤ s) (ha : 0 < a) (he : 2 ≤ a*(ε/2)*(L:ℝ)^3)
    (hf : ∀ x, |f x| ≤ 1) (ht : tail s f (ε/2*(L:ℝ)^3) ≤ 2*Real.exp (-a*(L:ℝ)^3))
    (hb : |b| ≤ 1) :
    (∑ σ, spinLaw s 0 σ * Real.exp (a*(b*Df f σ))) ≤ Real.exp (a*ε*(L:ℝ)^3) := by
  let t := a*(ε/2)*(L:ℝ)^3
  let d := a*(L:ℝ)^3
  let A := {σ | ε/2*(L:ℝ)^3 < |Df f σ|}
  have hx (σ : Spin (Site L)) : spinLaw s 0 σ * Real.exp (a*(b*Df f σ)) ≤
      spinLaw s 0 σ * Real.exp t + A.indicator (spinLaw s 0) σ * Real.exp d := by
    have hn := (spinLaw_pos hs 0 σ).le
    have hu : b*Df f σ ≤ |Df f σ| := (le_abs_self (b*Df f σ)).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb)
    by_cases h : σ ∈ A
    · rw [Set.indicator_of_mem h]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu.trans (Df_bound hf σ)) ha.le)) hn)
    rw [Set.indicator_of_notMem h,zero_mul,add_zero]
    have hv : |Df f σ| ≤ ε/2*(L:ℝ)^3 := le_of_not_gt h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left (hu.trans hv) ha.le).trans_eq (mul_assoc _ _ _).symm)) hn
  apply (sum_le_sum fun σ _ => hx σ).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,spinLaw_total hs,one_mul]
  simp only [tail,Dyson.Core.prob,tsum_fintype] at ht
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (Real.exp_pos d).le)).trans
  rw [mul_assoc,← Real.exp_add,neg_mul,show -d+d=0 by ring,Real.exp_zero,mul_one,
    show a*ε*(L:ℝ)^3=t+t by unfold t; ring,Real.exp_add]
  have hh : 3 ≤ Real.exp t := by linarith [show 2 ≤ t from he,Real.add_one_le_exp t]
  nlinarith

theorem mgf (hs : 0 ≤ s) (hc : Uniform s) (u : Point) (hε : 0 < ε) :
    ∃ a > 0, ∀ᶠ n in atTop, ∀ g : Site (side n) → ℝ, (∀ x, |g x| ≤ 1) →
    ∀ b : ℝ, |b| ≤ 1 →
      (∑ σ, spinLaw s 0 σ * Real.exp (a*(b*Df (delta u g) σ))) ≤
        Real.exp (a*ε*(side n:ℝ)^3) := by
  obtain ⟨a,ha,K,h⟩ := delta_tail hs hc u (show 0 < ε/2 by positivity)
  refine ⟨a,ha,?_⟩
  have ht := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp side_limit).const_mul_atTop
    (by positivity : 0 < a*(ε/2))
  filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop K] with n h₁ h₂
  intro g hg b hb
  exact scalar hs ha h₁ (delta_bound _ hg) (h (by unfold side; omega) g hg) hb

end Dyson.Core.Cross
