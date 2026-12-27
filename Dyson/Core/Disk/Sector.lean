module
public import Dyson.Core.Disk.Product
public import Dyson.Core.Pin.KMS

@[expose] public section
noncomputable section
namespace Dyson.Core.Disk
open Finset Matrix HalfPlane Complex Function
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {w : Equiv.Perm α → ℝ} {x y : α → ℂ} {u v a b c : ℂ} {M : α → Two}
open Pin
open scoped ComplexConjugate
variable {z q : ℝ} {L : ℕ} [NeZero L] {s : ℝ}

theorem axial (hz : z ∈ Set.Ico (0:ℝ) 1) (hv : -(1-z) < v.re) :
    Strict (singleField v * tilt z) := by
  intro t ht
  simp only [send,singleField,tilt,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,vec,charge]
  norm_num
  have ha : z < Real.exp v.re := by linarith [Real.add_one_le_exp v.re]
  have he : Real.exp v.re = Real.exp (v.re/2)*Real.exp (v.re/2) := by
    rw [← Real.exp_add,add_halves]
  rw [Complex.norm_exp,Complex.norm_exp,abs_of_nonneg hz.1]
  simp only [Complex.div_ofNat_re,Complex.neg_re,neg_div,Real.exp_neg]
  rw [inv_mul_lt_iff₀ (Real.exp_pos _),← he]
  exact (mul_le_of_le_one_right hz.1 ht).trans_lt ha

theorem spread (hu : ‖u‖ ≤ z) (hz : z < 1) (hv : |v.im| < (1-z)/8) :
    0 < ((Complex.exp (v/2)*(1+u)) * conj (Complex.exp (-(v/2))*(1-u))).re := by
  have hp : 0 ≤ z := (norm_nonneg _).trans hu
  let t := (v.im:ℂ)*I
  let B := (1+u)*conj (1-u)
  have ht : ‖t‖ = |v.im| := by simp [t]
  have he : ‖Complex.exp t - 1‖ ≤ 2*|v.im| := by
    rw [← ht]; exact norm_exp_sub_one_le (by rw [ht]; linarith)
  have hb : ‖B‖ ≤ 4 := by
    unfold B; rw [norm_mul,norm_conj]
    have h1 : ‖1+u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h2 : ‖1-u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    nlinarith [mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)]
  have hx : |((Complex.exp t - 1)*B).re| < 1-z := by
    apply (abs_re_le_norm _).trans_lt
    rw [norm_mul]
    exact (mul_le_mul he hb (norm_nonneg _) (by positivity)).trans_lt (by linarith)
  have hr : B.re = 1 - ‖u‖^2 := by
    simp [B,mul_re,Complex.sq_norm,Complex.normSq_apply]; ring
  have hq : v/2 + conj (-(v/2)) = t := by
    apply Complex.ext <;>
      simp only [t,add_re,add_im,conj_re,conj_im,neg_re,neg_im,div_ofNat_re,div_ofNat_im,
        mul_I_re,mul_I_im,ofReal_re,ofReal_im] <;> ring
  rw [map_mul,← Complex.exp_conj,show Complex.exp (v/2) * (1+u) *
      (Complex.exp (conj (-(v/2)))*conj (1-u)) =
    Complex.exp (v/2) * Complex.exp (conj (-(v/2))) * B by unfold B; ring,
    ← Complex.exp_add,hq]
  rw [sub_mul,one_mul,sub_re] at hx
  nlinarith [(abs_lt.mp hx).1,norm_nonneg u]

theorem transverse (hz : z ∈ Set.Ico (0:ℝ) 1) (hv : |v.im| < (1-z)/8) :
    Strict (xField v * tilt z) := by
  intro t ht
  let u := (z:ℂ)*t
  let a := send (xField v * tilt z) t true
  let b := send (xField v * tilt z) t false
  have hu : ‖u‖ ≤ z := by
    unfold u; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hz.1]
    exact mul_le_of_le_one_right hz.1 ht
  have hadd : a+b = Complex.exp (v/2)*(1+u) := by
    simp [a,b,u,send,tilt,xField,mulVec,dotProduct,vec]; ring
  have hsub : a-b = Complex.exp (-(v/2))*(1-u) := by
    simp [a,b,u,send,tilt,xField,mulVec,dotProduct,vec]; ring
  have he := spread hu hz.2 hv
  rw [← hadd,← hsub] at he
  change ‖b‖ < ‖a‖
  apply lt_of_pow_lt_pow_left₀ (n := 2) (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [mul_re,conj_re,conj_im,add_re,sub_re,add_im,sub_im,Complex.normSq_apply] at he ⊢
  linarith

end Dyson.Core.Disk
