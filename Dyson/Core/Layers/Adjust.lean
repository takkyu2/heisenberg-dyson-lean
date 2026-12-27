module
public import Dyson.Core.Layers.Bounds
public import Dyson.Core.Rigidity.Obstruction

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

open Rigidity
variable {k : ℕ}

def tilt (n : Size) (s t : ℝ) (z : ℂ) := Complex.exp
  (-((logZ (H n s) + t*vol n*line s 2:ℝ):ℂ) - ((t*vol n*m s:ℝ):ℂ)*z)

def field (z : ℂ) := 2+z

def adjusted (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ)
    (i : Ω ι n k) (z : ℂ) := tilt n s t z * raw p n B s t k i (field z)

theorem norm_tilt (n : Size) (s t : ℝ) (z : ℂ) : ‖tilt n s t z‖ =
    Real.exp (-logZ (H n s) - t*vol n*line s (field z).re) := by
  simp only [tilt,Complex.norm_exp,Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,line,field,Complex.add_re,Complex.re_ofNat]
  congr 1; ring

theorem adj_diff (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (k : ℕ) (i : Ω ι n k) :
    Differentiable ℂ (adjusted p n B s t k i) := by
  have hc : Differentiable ℂ (tilt n s t) := by unfold tilt; fun_prop
  exact hc.mul ((raw_diff _ _ _ _ _ _ i).comp (show Differentiable ℂ field by unfold field; fun_prop))

theorem field_in (hz : ‖w‖ < 2) : 0 < (field w).re ∧ ‖field w‖ ≤ 4 := by
  constructor
  · simp only [field,Complex.add_re,Complex.re_ofNat]
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  · refine (norm_add_le _ _).trans ?_
    norm_num; linarith

theorem adj_free (p : ι → Noise) (n : Size) (B : ℕ) (hs : 0 ≤ s-t*loadFactor B)
    (ht : 0 < t) (hk : 0 < k) (i : Ω ι n k) (hz : ‖w‖ < 2) :
    adjusted p n B s t k i w ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (raw_free p n B hs ht (field_in hz).1 hk i)

theorem adj_upper (hh : ‖moment p n B s t k (field w) (-conj (field w))‖ ≤
      2*Real.exp (a+2*logZ (H n s)))
    (hu : Real.log 2 + a ≤ b+2*(t*vol n)*line s (field w).re) :
    ∑ i, ‖adjusted p n B s t k i w‖^2 ≤ Rigidity.count (Ω ι n k) * Real.exp b := by
  simp only [adjusted,norm_mul,mul_pow,← Finset.mul_sum,diagonal,norm_tilt,
    ← Real.exp_nat_mul,Nat.cast_ofNat]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  have he (x : ℝ) : 2 * Real.exp x = Real.exp (Real.log 2+x) := by
    rw [Real.exp_add,Real.exp_log (by norm_num)]
  rw [he,← Real.exp_add]
  rw [Real.exp_le_exp]
  linarith

theorem adj_lower (hh : Real.exp (two n B W p s t 2 y + 2*logZ (H n s))/2 ≤
      ‖moment p n B s t k 2 y‖)
    (hu : b+Real.log 2+t*vol n*(line s 2 + line s y) ≤ two n B W p s t 2 y) :
    Rigidity.count (Ω ι n k)*Real.exp b ≤
      ‖∑ i, adjusted p n B s t k i 0 * adjusted p n B s t k i ((y:ℂ)-2)‖ := by
  have h₀ : field 0 = 2 := by simp [field]
  have hy : field ((y:ℂ)-2) = y := by unfold field; ring
  simp only [adjusted,mul_mul_mul_comm (tilt n s t 0) _ (tilt n s t ((y:ℂ)-2)),
    ← Finset.mul_sum,norm_mul,norm_tilt,h₀,hy,Complex.ofReal_re,Complex.re_ofNat]
  rw [norm_mean,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have he : Real.exp b*2 = Real.exp (b+Real.log 2) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
  rw [he,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

end Dyson.Core.Layers
