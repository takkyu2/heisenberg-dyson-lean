module
public import Dyson.Core.Curvature.Upper
public import Dyson.Core.Layers.Radius

@[expose] public section
noncomputable section
namespace Dyson.Core.Curvature
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {P Q A B H F : Mat ι} {a : Lift α} {f : α → ℝ}
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y : ℝ}


open Layers (Sharp radiusTail)

def far (L : ℕ) [NeZero L] (s ε : ℝ) :=
  (radiiSq (Site L)).filter fun r => ε < |radius r/(L:ℝ)^3 - m s|
def reject (L : ℕ) [NeZero L] (s ε : ℝ) := ∑ r ∈ far L s ε, sphere (Site L) r

theorem disjoint_spin (α : Type) [Fintype α] [DecidableEq α] (h : r ≠ t) :
    sphere α r * sphere α t = 0 := by
  have he := mul_assoc (sphere α r) (C α) (sphere α t)
  rw [left_eigen,right_eigen,Matrix.smul_mul,Matrix.mul_smul] at he
  have hf := sub_eq_zero.mpr he
  rw [← sub_smul,smul_eq_zero] at hf
  exact hf.resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))

theorem disjoint_sum (α : Type) [Fintype α] [DecidableEq α] (R : Finset ℝ) :
    Orth (∑ r ∈ R, sphere α r) := by
  constructor
  · simp only [star_sum,sphere,proj_star]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum,sum_eq_single_of_mem r hr fun t _ ht => disjoint_spin _ ht.symm]
  exact proj_idem C_hermitian r

theorem reject_sat (L : ℕ) [NeZero L] (s ε : ℝ) :
    Commute (reject L s ε) (torusOp L s 0) :=
  Commute.sum_left _ _ _ fun r _ => ((sat_inv _ _).sphere r).symm

theorem reject_p (L : ℕ) [NeZero L] (s ε : ℝ) :
    p s (reject L s ε) = radiusTail L s ε := by
  simp only [reject,p,far,size,Finset.sum_mul,trace_sum,Complex.re_sum,Finset.sum_div,
    radiusTail,sum_filter,spinSquaredLaw,sphereWeight,base]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp

theorem reject_selection (s : ℝ) (hv : 2 < ε*(L:ℝ)^3) :
    reject L s ε * K L s 1 0 * reject L s (ε/2) = reject L s ε * K L s 1 0 := by
  rw [reject,reject,Finset.mul_sum]
  have hi : far L s (ε/2) ⊆ radiiSq (Site L) := filter_subset _ _
  have hz (t : ℝ) (ht : t ∈ radiiSq (Site L)) (hn : t ∉ far L s (ε/2)) :
      (∑ r ∈ far L s ε, sphere (Site L) r) * K L s 1 0 * sphere (Site L) t = 0 := by
    have hu := le_of_not_gt fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    rw [Finset.sum_mul,Finset.sum_mul]
    refine sum_eq_zero fun r hr => K_selection L s ?_
    have he := (mem_filter.mp hr).2
    have hh := abs_sub_le (radius r / (L:ℝ)^3) (radius t / (L:ℝ)^3) (m s)
    rw [← sub_div,abs_div,abs_of_pos (volume_pos L)] at hh
    have hf : ε/2 < |radius r-radius t|/(L:ℝ)^3 := by linarith
    linarith [(lt_div_iff₀ (volume_pos L)).mp hf]
  rw [sum_subset hi hz,← Finset.mul_sum,sphere_sum,mul_one]

theorem reject_loss (hs : 0 ≤ s) (hv : 2 < ε*(L:ℝ)^3) :
    -stress s (reject L s ε) ≤ 12*s*radiusTail L s ε +
      72*s^2*(L:ℝ)^3*(radiusTail L s ε + radiusTail L s (ε/2)) := by
  have h := loss (P := reject L s ε) (Q := reject L s (ε/2)) hs (disjoint_sum _ _) (disjoint_sum _ _) (reject_sat L s ε)
    (reject_sat L s (ε/2)) (reject_selection s hv)
  simpa only [reject_p] using h

theorem tail_nonneg (L : ℕ) [NeZero L] (s ε : ℝ) : 0 ≤ radiusTail L s ε :=
  sum_nonneg fun r _ => ite_nonneg (sphere_weight_nonneg L s r) le_rfl

theorem tail_limit (h : Sharp s) (hε : 0 < ε) (n : ℕ) :
    Tendsto (fun k => (side k:ℝ)^n * radiusTail (side k) s ε) atTop (𝓝 0) := by
  obtain ⟨C,hC,c,hc,ht⟩ := h ε hε
  have hl := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (side_limit.const_mul_atTop hc)).const_mul (C/c^n)
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards with k
    exact mul_nonneg (by positivity) (tail_nonneg _ _ _)
  filter_upwards [ht] with k hk
  apply (mul_le_mul_of_nonneg_left hk (pow_nonneg (Nat.cast_nonneg _) n)).trans
  simp only [Function.comp_apply,mul_pow,neg_mul]
  exact le_of_eq (by field_simp)

theorem volume_top : Tendsto (fun k => (side k:ℝ)^3) atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp side_limit

theorem loss_limit (hs : 0 ≤ s) (h : Sharp s) (hε : 0 < ε) :
    Tendsto (fun k => stress s (reject (side k) s ε)) atTop (𝓝 0) := by
  have ht := tail_limit h hε 0
  simp only [pow_zero,one_mul] at ht
  have hu := ht.const_mul (12*s)
  rw [mul_zero] at hu
  have hl := (hu.add (((tail_limit h hε 3).add (tail_limit h (half_pos hε) 3)).const_mul
    (72*s^2))).neg
  simp only [zero_add,mul_zero,neg_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [(volume_top.const_mul_atTop hε).eventually (eventually_gt_atTop 2)] with k hk
    have he := reject_loss hs hk
    rw [mul_assoc (72*s^2),mul_add ((side k:ℝ)^3)] at he
    exact neg_le.mp he
  filter_upwards with k
  rw [← reject_p]
  exact stress_upper hs (disjoint_sum _ _) (reject_sat _ _ _)

end Dyson.Core.Curvature
