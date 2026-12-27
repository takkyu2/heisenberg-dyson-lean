module
public import Dyson.Bloch.Powers

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Pass Dilute Filter Topology

variable {i j k r : ℕ} {s t u h z : ℝ}

open Real Thermal

def headCoeff := scarCoeff*zeta (3/2) + 3*damageCoeff
theorem headCoeff_pos : 0 < headCoeff :=
  add_pos (mul_pos scarCoeff_pos (zeta_pos (by norm_num))) (mul_pos (by norm_num) damageCoeff_pos)

theorem free_positive (hs : 0 ≤ s) : 0 ≤ Thermal.heat s 0 :=
  ge_of_tendsto' (heat_limit hs) fun _ => torHeat_pos _ _

theorem free_summable (hs : 1 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun n : ℕ => z^(n+1)*Thermal.heat (((n:ℝ)+1)*s) 0) := by
  have ht : 0 ≤ s := by linarith
  apply Summable.of_nonneg_of_le _ _ (return_expansion hs).1
  · intro n; exact mul_nonneg (pow_nonneg hz.1 _) (free_positive (by positivity))
  · intro n; exact mul_le_of_le_one_left (free_positive (by positivity)) (pow_le_one₀ hz.1 hz.2)

theorem size_one (hs : Bracket s i) : 1 ≤ s := (one_le_pow₀ (size_ge i)).trans (size_time hs).1

theorem head_term (hs : Bracket s i) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (he : exp (-(chargeRate*dyad i/2)) ≤ 1/unitSize i ^ 86)
    (hj : j ∈ range (2*cutoff i+1)) :
    z^(j+1)*heatInf i ((↑(j+1:ℕ):ℝ)*s) (dyad i) ≤
    z^(j+1)*Thermal.heat (((j:ℝ)+1)*s) 0 +
      scarCoeff/unitSize i ^ 43 * (1/((j:ℝ)+1)^(3/2:ℝ)) + damageCoeff/unitSize i ^ 86 := by
  have hp := size_pos i
  have hq := scarCoeff_pos
  have hl := damageCoeff_pos
  have hv := damage_small hs (Nat.succ_le_of_lt (mem_range.mp hj)) he
  have ht := add_le_add (scar_small hs (Nat.succ_pos j)) hv
  have hd := (mul_le_mul_of_nonneg_left ht (pow_nonneg hz.1 (j+1))).trans
    (mul_le_of_le_one_left (by have := rate3_pos (Nat.succ_pos j); positivity)
      (pow_le_one₀ hz.1 hz.2))
  rw [heatInf,Nat.cast_add,Nat.cast_one]
  rw [rate3,Nat.cast_succ,show scarCoeff/((((j:ℝ)+1)^(3/2:ℝ))*unitSize i ^ 43) =
    scarCoeff/unitSize i ^ 43 * (1/((j:ℝ)+1)^(3/2:ℝ)) by ring] at hd
  linarith only [hd]

theorem head_small (hs : Bracket s i) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (he : exp (-(chargeRate*dyad i/2)) ≤ 1/unitSize i ^ 86) :
    (∑ j ∈ range (2*cutoff i+1), z^(j+1)*heatInf i ((↑(j+1:ℕ):ℝ)*s) (dyad i)) ≤
    returnSum s z + headCoeff/unitSize i ^ 43 := by
  have ht := sum_le_sum (fun j hj => head_term hs hz he (j := j) hj)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,sum_const,card_range,
    nsmul_eq_mul] at ht
  have hp := size_pos i
  have hv := hs.pos
  have ha := scarCoeff_pos
  have hd := damageCoeff_pos
  have hm := (free_summable (size_one hs) hz).sum_le_tsum (range (2*cutoff i+1))
    (fun _ _ => mul_nonneg (pow_nonneg hz.1 _) (free_positive (by positivity)))
  have hn := (powers_summable (show (1:ℝ) < 3/2 by norm_num)).sum_le_tsum
    (range (2*cutoff i+1)) (fun _ _ => by positivity)
  rw [← zeta_tsum (by norm_num : (1:ℝ) < 3/2)] at hn
  have hu : ((2*cutoff i+1:ℕ):ℝ)*(damageCoeff/unitSize i ^ 86) ≤ 3*damageCoeff/unitSize i ^ 43 := by
    apply (mul_le_mul_of_nonneg_right (count_bound i) (by positivity :
      0 ≤ damageCoeff/unitSize i ^ 86)).trans
    field_simp
    nlinarith [one_le_pow₀ (n := 3) (size_ge i)]
  apply ht.trans
  exact (add_le_add (add_le_add hm (mul_le_mul_of_nonneg_left hn (by positivity))) hu).trans_eq
    (by rw [headCoeff,returnSum]; ring)

end Dyson.Bloch
