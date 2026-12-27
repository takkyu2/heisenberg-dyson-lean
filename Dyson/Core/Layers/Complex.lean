module
public import Dyson.Core.Layers.Generator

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

variable {k : ℕ}
theorem bias_im (n : Size) (t : ℝ) (w : ℂ) :
    bias n t w = bias n t (w.re:ℂ) + Complex.I • ((t*w.im) • Z n) := by
  have he : w • Z n = (w.re:ℂ) • Z n + Complex.I • ((w.im:ℂ) • Z n) := by
    rw [smul_smul,← add_smul,mul_comm Complex.I,Complex.re_add_im]
  rw [bias,he,smul_add,bias,Complex.coe_smul w.im,smul_comm t Complex.I,smul_smul]

theorem both_im (n : Size) (t : ℝ) (u v : ℂ) :
    together (bias n t u) (bias n t v) =
      together (bias n t (u.re:ℂ)) (bias n t (v.re:ℂ)) +
        Complex.I • together ((t*u.im) • Z n) ((t*v.im) • Z n) := by
  rw [bias_im n t u,bias_im n t v,add_together]
  simp only [together,map_smul,smul_add]

theorem full_im (p : ι → Noise) (n : Size) (B : ℕ) (s t : ℝ) (u v : ℂ) :
    full p n B s t u v = full p n B s t u.re v.re +
      Complex.I • together ((t*u.im) • Z n) ((t*v.im) • Z n) := by
  rw [full,generator,both_im,← add_assoc]; rfl

theorem real_eq (n : Size) (s t x y : ℝ)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term) :
    ‖trace (exp (full p n B s t x y))‖ =
      Real.exp (two n B W p s t x y + 2*logZ (H n s)) := by
  have hh := second n B W p s t x y
  rw [identify n s t x y hp,← trExp_trace hh,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (trExp_pos hh),two,Replicas.normalized,sub_add_cancel,logZ,
    Real.exp_log (trExp_pos hh)]

theorem complex_le (n : Size) (s t : ℝ) (w : ℂ)
    (hp : reward B W + loadFactor B • links = ∑ j, (p j).term) :
    ‖trace (exp (full p n B s t w (-conj w)))‖ ≤
      Real.exp (two n B W p s t w.re (-w.re) + 2*logZ (H n s)) := by
  rw [full_im,Complex.neg_re,Complex.conj_re,identify n s t _ _ hp,two,
    Replicas.normalized,sub_add_cancel,logZ,Real.exp_log (trExp_pos (second _ _ _ _ _ _ _ _))]
  apply FreeEnergy.norm_exp (second _ _ _ _ _ _ _ _)
  have hz (a : ℝ) := (Z_h n).smul (IsSelfAdjoint.all a)
  rw [conjTranspose_smul,(together_h (hz _) (hz _)).eq,Complex.star_def,
    Complex.conj_I,neg_smul]

end Dyson.Core.Layers
