module
public import Dyson.Gas.Band

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

open Dyson.Thermal (gap zeta)
variable {z b₀ : ℝ}

def money (μ : Mesh L) (n : ℕ) (s z : ℝ) (J : ℕ) :=
  ∑ j ∈ range J, z^(j+1) * tagged μ n s (j+1)
def bond (s z : ℝ) (J : ℕ) :=
  ∑ j ∈ range J, z^(j+1) * gap ((j+1)*s)

def bill (μ : Mesh L) (s : ℝ) :=
  Collision.dust (s/2) μ.d + s/2*meshError μ (s/2)
def scatterPrice := 100000000*zeta 2

theorem scatterPrice_pos : 0 < scatterPrice :=
  mul_pos (by norm_num) (Thermal.zeta_pos (by norm_num))

theorem weighted (μ : Mesh L) (hb : 2 ≤ b₀) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hn : n*μ.d = b₀^8/2) (J : ℕ) :
    |money μ n (b₀^8) z J + b₀^8*Cubic.Q*bond (b₀^8) z J| ≤
      scatterPrice/b₀^13 + J*bill μ (b₀^8) := by
  have hp : 0 < b₀ := by linarith
  have hs : ∑ j ∈ range J, (1/((j:ℝ)+1)^2) ≤ zeta 2 := by
    rw [Thermal.zeta_tsum (by norm_num)]
    simpa only [Real.rpow_ofNat] using
      (Thermal.powers_summable (by norm_num : (1:ℝ)<2)).sum_le_tsum (range J) (fun _ _ => by positivity)
  have hi : ∑ j ∈ range J, (100000000/(((j:ℝ)+1)^2*b₀^13) + bill μ (b₀^8)) ≤
      scatterPrice/b₀^13 + J*bill μ (b₀^8) := by
    have he (x : ℝ) : 100000000/(x^2*b₀^13) = (100000000/b₀^13)*(1/x^2) := by ring
    simp_rw [he,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,card_range]
    exact add_le_add (le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
      (le_of_eq (by unfold scatterPrice;ring))) le_rfl
  rw [money,bond,Finset.mul_sum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ hi
  apply sum_le_sum;intro j _
  rw [mul_left_comm (b₀^8*Cubic.Q),← mul_add,abs_mul,abs_of_nonneg (pow_nonneg hz.1 _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)).trans
    (two_labels μ hb (by simp) hn)

theorem money_error (μ : Mesh L) (hs : 256 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hn : n*μ.d = s/2) (J : ℕ) :
    |money μ n s z J + s*Cubic.Q*bond s z J| ≤
      scatterPrice/s^(13/8:ℝ) + J*bill μ s := by
  have hp : 0 < s := by linarith
  let y := s^(1/8:ℝ)
  have hy : y^8=s := by
    unfold y;rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hb : 2 ≤ y := by
    by_contra! h
    have hn := pow_lt_pow_left₀ h (by unfold y;positivity) (by decide : (8:ℕ) ≠ 0)
    linarith
  have ht := weighted μ hb hz (hn.trans (by rw [hy])) J
  rw [hy,show y^13 = s^(13/8:ℝ) by unfold y;rw [← Real.rpow_mul_natCast hp.le];norm_num] at ht
  exact ht

end Dyson.Gas
