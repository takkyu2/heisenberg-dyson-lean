module
public import Dyson.Core.Stable.Torus
public import Dyson.Core.Tensor

@[expose] public section
noncomputable section
namespace Dyson.Core.Disk
open Finset Matrix HalfPlane Complex Function
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {w : Equiv.Perm α → ℝ} {x y : α → ℂ} {u v a b c : ℂ} {M : α → Two}

def cayley (x : ℂ) := I * ((1+x)/(1-x))

theorem sub_ne (h : ‖u‖ < 1) : 1-u ≠ 0 :=
  sub_ne_zero.mpr (fun he => by simp [← he] at h)

theorem cayley_upper (h : ‖u‖ < 1) : 0 < (cayley u).im := by
  rw [cayley,I_mul_im,div_re,← add_div]
  apply div_pos _ (normSq_pos.mpr (sub_ne h))
  have ht : ‖u‖^2 < 1 := by nlinarith [norm_nonneg u]
  rw [Complex.sq_norm,Complex.normSq_apply] at ht
  simp only [sub_re,add_re,add_im,sub_im,one_re,one_im]
  linarith

theorem cayley_pair (h : ‖u‖ < 1) (g : ‖v‖ < 1) :
    (cayley u + cayley (-v)) * ((1-u)*(1- -v)) = 2*I*(1+u*v) := by
  have hu := sub_ne h
  have hv := sub_ne (u := -v) (by simpa)
  rw [sub_neg_eq_add] at hv ⊢
  unfold cayley
  rw [sub_neg_eq_add]
  field_simp; ring

def paired (w : Equiv.Perm α → ℝ) (x y : α → ℂ) :=
  ∑ π, (w π:ℂ) * ∏ i, (1+x i*y (π i))

theorem open_pair (h : Free (symbol w)) (hx : ∀ i, ‖x i‖ < 1) (hy : ∀ i, ‖y i‖ < 1) :
    paired w x y ≠ 0 := by
  let z : α ⊕ α → ℂ := Sum.elim (fun i => cayley (x i)) (fun i => cayley (-y i))
  have hu : Upper z := by
    rintro (i|i)
    · exact cayley_upper (hx i)
    exact cayley_upper (by simpa using hy i)
  let r := (∏ i, (1-x i)) * ∏ i, (1- -y i)
  have hr : r ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => sub_ne (hx i))
    (prod_ne_zero_iff.mpr fun i _ => sub_ne (by simpa using hy i))
  have he : symbol w z * r = (∏ _i : α, 2*I) * paired w x y := by
    rw [symbol,paired,Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [mul_assoc,mul_left_comm _ (w π:ℂ)]
    congr 1
    unfold r wires
    rw [← Equiv.prod_comp π (fun i => 1- -y i),← prod_mul_distrib,← prod_mul_distrib,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => cayley_pair (hx i) (hy (π i))
  exact fun hf => (mul_ne_zero (h z hu) hr) (he.trans (by rw [hf,mul_zero]))

theorem closed_pair [Nonempty α] (h : Free (symbol w)) (hx : ∀ i, ‖x i‖ < 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    paired w x y ≠ 0 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖x i‖) univ_nonempty
  obtain ⟨r,h1,h2⟩ := exists_between (hx i)
  have hr := (norm_nonneg _).trans_lt h1
  have ht : ∀ j, ‖x j / (r:ℂ)‖ < 1 := fun j => by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr]
    exact (hi j (mem_univ _)).trans_lt h1
  have hs : ∀ j, ‖(r:ℂ)*y j‖ < 1 := fun j => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (hy j)).trans_lt h2
  convert open_pair h ht hs using 1
  simp only [paired,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),← mul_assoc]

end Dyson.Core.Disk
