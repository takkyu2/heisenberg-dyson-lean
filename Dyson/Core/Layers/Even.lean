module
public import Dyson.Core.Layers.Sample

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

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def odd (G : A) (x : ℝ) := (1/2:ℝ) • (exp (x • G) - exp (x • (-G)))
def center (G : A) (d h : ℝ) := (dslope (odd G) 0 (amp d h))^2

theorem odd_prime (G : A) : HasDerivAt (odd G) G 0 := by
  have hh := ((hasDerivAt_exp_smul_const G (0:ℝ)).sub
    (hasDerivAt_exp_smul_const (-G) (0:ℝ))).const_smul (1/2:ℝ)
  simp only [zero_smul,exp_zero,one_mul,Pi.sub_def,Pi.smul_def] at hh
  rw [sub_neg_eq_add,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at hh
  exact hh

theorem center_zero (G : A) (d : ℝ) : center G d 0 = G^2 := by
  simp only [center,amp,mul_zero,zero_div,Real.sqrt_zero,dslope_same,(odd_prime G).deriv]

theorem center_cont (G : A) (d : ℝ) : ContinuousAt (center G d) 0 := by
  have hm : ContinuousAt (amp d) 0 := by unfold amp; fun_prop
  exact ((continuousAt_dslope_same.mpr (odd_prime G).differentiableAt).comp_of_eq hm
    (by simp [amp])).pow 2

variable [NormedAlgebra ℚ A]

theorem odd_square (G : A) (x : ℝ) :
    exp ((2*x) • G) + exp ((-(2*x)) • G) = (2:ℝ) • (1 + (2:ℝ) • (odd G x)^2) := by
  let U := x • G
  have he : exp U * exp (-U) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl U).neg_right,add_neg_cancel,exp_zero]
  have hf : exp (-U) * exp U = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl U).neg_left,neg_add_cancel,exp_zero]
  rw [two_mul,add_smul,neg_smul,add_smul,neg_add,odd,smul_neg,smul_pow,
    NormedSpace.exp_add_of_commute (Commute.refl _),NormedSpace.exp_add_of_commute (Commute.refl _)]
  change exp U * exp U + exp (-U) * exp (-U) =
    (2:ℝ) • (1 + (2:ℝ) • (((1/2:ℝ)^2) • (exp U - exp (-U))^2))
  rw [sq (exp U - _),sub_mul,mul_sub,mul_sub,he,hf]
  module

theorem average_sign (G : A) (hd : 0 < d) (hh : 0 < h) :
    ∑ b : Bool, exp (signed d h b • G) =
      (2:ℝ) • (1 + (d*h) • center G d h) := by
  have hx : 0 < amp d h := Real.sqrt_pos.mpr (by positivity)
  have he : amp d h ^ 2 = d*h/2 := Real.sq_sqrt (by positivity)
  have hv : odd G (amp d h) = amp d h • dslope (odd G) 0 (amp d h) := by
    rw [dslope_of_ne _ hx.ne',_root_.slope,vsub_eq_sub,sub_zero,smul_inv_smul₀ hx.ne',
      show odd G 0 = 0 by simp [odd],sub_zero]
  rw [Fintype.sum_bool]
  simp only [signed,↓reduceIte,Bool.false_eq_true]
  rw [odd_square,hv,smul_pow,he,smul_smul,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  rfl

def expansion (G : ι → A) (t h : ℝ) :=
  1 + h • t • ∑ i, center (G i) (t*Fintype.card ι) h

theorem expansion_zero (G : ι → A) (t : ℝ) : expansion G t 0 = 1 := by simp [expansion]

omit [NormedAlgebra ℚ A] in
theorem expansion_prime (G : ι → A) (t : ℝ) :
    HasDerivAt (expansion G t) (t • ∑ i, G i ^ 2) 0 := by
  let U (h : ℝ) := ∑ i, center (G i) (t*Fintype.card ι) h
  have hu : Tendsto U (𝓝[≠] 0) (𝓝 (∑ i, G i ^ 2)) := by
    apply tendsto_finsetSum
    intro i _
    rw [← center_zero (G i) (t*Fintype.card ι)]
    exact (center_cont _ _).tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (tendsto_const_nhds.smul hu).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  simp only [zero_add,expansion,zero_smul,add_zero,add_sub_cancel_left,inv_smul_smul₀ hh,U]

theorem sum_sign [Nonempty ι] (G : ι → A) (ht : 0 < t) (hh : 0 < h) :
    (∑ j : ι × Bool, exp (signed (t*Fintype.card ι) h j.2 • G j.1)) =
      (Fintype.card (ι × Bool):ℝ) • expansion G t h := by
  rw [Fintype.sum_prod_type]
  have hp : 0 < t * Fintype.card ι := by positivity
  simp only [average_sign _ hp hh,← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,expansion,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  module

end Dyson.Core.Layers
