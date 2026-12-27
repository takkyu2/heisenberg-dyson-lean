module
public import Dyson.Core.Cross.Frame

@[expose] public section
noncomputable section
namespace Dyson.Core.Cross
open Finset Matrix Squares MeasureSpin Bridge Boxes Packing FreeEnergy Windows Angular Quantum Dyson.Core.Geometry Filter Topology NormedSpace
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {C : ℝ} {N : ℕ} {g f : Site L → ℝ} {u v : Point}

theorem slack {q r l : ℝ} (hl : 0 ≤ l) (hr : 1 ≤ r) (hq : r ≤ q)
    (hu : l ≤ (q+1)*r) (hv : q^3*r^3 ≤ l^3) :
    l^3 - q^3*r^3 + q^3 * (r^3 * (3*N/r)) ≤ l^3 * ((9+3*N)/r) := by
  have ht := numeric hl hr hq hu (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num)
  have hr' : 0 < r := by linarith
  have hq' : 0 < q := hr'.trans_le hq
  have hh : l^3 - q^3*r^3 ≤ 9*q^3*r^2 := by nlinarith [show 0 ≤ q^3*r^2 by positivity]
  rw [← mul_div_assoc _ _ r,← mul_div_assoc _ _ r,← mul_div_assoc _ _ r,
    ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hr']
  nlinarith only [mul_le_mul_of_nonneg_right hh hr'.le,hv,
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) N)]

theorem boundary_delta (hl : R ≤ L) (hl' : R^2 ≤ L) (hu : near 0 u N) (hg : ∀ x, |g x| ≤ 1)
    (w : Labels L R → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    |∑ x, delta u g x * w (label (NeZero.pos R) hl x)| ≤
      (L:ℝ)^3 * ((9+3*N)/(R:ℝ)) := by
  let f (x : Site L) := delta u g x * w (label (NeZero.pos R) hl x)
  let E := grid hl (0 : Site L)
  have hf (x) : |f x| ≤ 1 := by
    unfold f; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (delta_bound u hg x)
  have ht := Packing.remove E f (fun i => f (E i)) hf
  simp only [sub_self,abs_zero,sum_const_zero,add_zero,Fintype.card_prod,
    volume,labels_card,Nat.cast_mul,Nat.cast_pow] at ht
  have hi (k : Labels L R) :
      |∑ i : Site R, f (E (k,i))| ≤ (R:ℝ)^3 * (3*N/R) := by
    have he (i : Site R) : f (E (k,i)) = delta u g (start k + liftPoint L i) * w k := by
      change f (0+start k+liftPoint L i) = _
      unfold f; rw [zero_add,inner_eq,label_inner]
    simp_rw [he]
    rw [← Finset.sum_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw k)).trans (cell_delta R hu hg _)
  have hh : |∑ p, f (E p)| ≤ (↑(L/R:ℕ):ℝ)^3 * ((R:ℝ)^3 * (3*N/R)) := by
    rw [Fintype.sum_prod_type]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hi i).trans_eq
      (by rw [sum_const,nsmul_eq_mul,card_univ,labels_card,Nat.cast_pow]))
  have hs := abs_sub_le (∑ i, f i) (∑ p, f (E p)) 0
  rw [sub_zero,sub_zero] at hs
  refine (hs.trans (add_le_add ht hh)).trans ?_
  refine slack (by positivity) (by exact_mod_cast NeZero.pos R) ?_ ?_ ?_
  · exact_mod_cast (Nat.le_div_iff_mul_le (NeZero.pos R)).mpr (by rwa [← sq])
  · have he := (Nat.lt_mul_div_succ L (NeZero.pos R)).le
    rw [mul_comm] at he
    exact_mod_cast he
  · rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.div_mul_le_self L R) 3

end Dyson.Core.Cross
