module
public import Dyson.Core.FieldLaw.Bridge

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

open Real
variable [NeZero k]

theorem split_chance (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : t ≤ h)
    (hl : t*(m s-d)*(L:ℝ)^3 - c ≤ phiL L s t*(L:ℝ)^3)
    (hu : phiL L s h ≤ h*(m s+d)) (u : Room L k) :
    chance s t u ≤ exp c * (chance s 0 u + fee L h d * chance s h u) := by
  let w := (m s-d)*(L:ℝ)^3
  have ha : exp (t*w) ≤ exp c * ratio L s t := by
    rw [ratio,← exp_add,exp_le_exp]; unfold w;linarith
  have hb : exp ((t-h)*w) ≤ exp c * fee L h d * ratio L s t / ratio L s h := by
    rw [le_div_iff₀ (ratio_pos _ _ _),ratio,ratio,fee]
    simp only [← exp_add,exp_le_exp]
    unfold w
    linarith [mul_le_mul_of_nonneg_right hu (volume_pos L).le]
  have h0 := (weights hs 0).nonneg u
  have hf := (loop_split ht hh (HalfPlane.plain u.1) w).trans
    (add_le_add ha (mul_le_mul_of_nonneg_right hb (zero_le_one.trans (loopField_ge _ _))))
  rw [chances hs t,chances hs h,div_le_iff₀ (ratio_pos _ _ _)]
  exact (mul_le_mul_of_nonneg_left hf h0).trans_eq (by ring)

theorem split_clock (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : t ≤ h)
    (hl : t*(m s-d)*(L:ℝ)^3 - c ≤ phiL L s t*(L:ℝ)^3)
    (hu : phiL L s h ≤ h*(m s+d)) {F : Room L k → ℝ} (hf : ∀ u, 0 ≤ F u) :
    clock s t F ≤ exp c * (clock s 0 F + fee L h d * clock s h F) := by
  simp only [clock_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  exact (mul_le_mul_of_nonneg_right (split_chance hs ht hh hl hu u) (hf u)).trans_eq (by ring)

theorem bridge (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : t ≤ h)
    (hl : t*(m s-d)*(L:ℝ)^3 - c ≤ phiL L s t*(L:ℝ)^3)
    (hu : phiL L s h ≤ h*(m s+d)) (hr : 0 < r) (hb : Real.log 2 / r ≤ h*d/2)
    {F : Room L k → ℝ} (hf : ∀ u, F u ∈ Set.Icc (0:ℝ) 1) :
    clock s t F ≤ exp c * (Mass.massLower L s d r + 2*fee L h d * clock s h F) := by
  apply (split_clock hs ht hh hl hu (fun u => (hf u).1)).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [C6 hs (ht.trans hh) hr hb hu hf]

theorem mass_small (hp : Mass.Lower s) (hd : 0 < d) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n in atTop, Mass.massLower (side n) s d r < ε := by
  obtain ⟨A,hA,b,hb,ha⟩ := hp _ hd
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have ht : Tendsto (fun n => Mass.extent (side n) r) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [side_limit.eventually (eventually_ge_atTop x),
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp side_limit).eventually
        (eventually_ge_atTop (x*r))] with n hx hy
    exact le_min hx ((le_div_iff₀ hr').mpr hy)
  have hx := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_neg_of_pos hb))
  have hu := hx.const_mul A
  rw [mul_zero] at hu
  filter_upwards [ha,hu.eventually (gt_mem_nhds he)] with n hn hy
  exact (hn r hr).trans_lt hy

end Dyson.Core.FieldLaw
