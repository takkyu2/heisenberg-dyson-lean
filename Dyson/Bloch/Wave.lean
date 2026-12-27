module
public import Dyson.Bloch.Local

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Angular

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem br_scale (r : ℂ) (A B : Mat ι) : br (r • A) B = r • br A B := by
  simp [br,smul_sub]

theorem br_scaled (r : ℂ) (A B : Mat ι) : br A (r • B) = r • br A B := by
  simp [br,smul_sub]

theorem br_add (A B C : Mat ι) : br (A+B) C = br A C + br B C := by
  simp only [br,add_mul,mul_add]; abel

omit [DecidableEq ι] in
theorem br_sum [Fintype κ] (A : κ → Mat ι) (B : Mat ι) :
    br (∑ i, A i) B = ∑ i, br (A i) B := by
  simp [br,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem br_summed [Fintype κ] (A : Mat ι) (B : κ → Mat ι) :
    br A (∑ i, B i) = ∑ i, br A (B i) := by
  simp [br,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem br_at {α : Type} [Fintype α] [DecidableEq α] {x y : α}
    (h : x ≠ y) (B C : Two) : br (place x B) (place y C) = 0 :=
  sub_eq_zero.mpr (place_commute h _ _).eq

variable {α : Type} [Fintype α] [DecidableEq α]
def wave (f : α → ℝ) := ∑ x, (f x:ℂ) • up x
def modeZ (f : α → ℝ) := ∑ x, (f x:ℂ)^2 • (az x + az x)

theorem wave_star (f : α → ℝ) : star (wave f) = ∑ x, (f x:ℂ) • dn x := by
  simp [wave,star_sum,star_smul]

theorem wave_br (f : α → ℝ) : br (wave f) (star (wave f)) = modeZ f := by
  rw [wave_star,wave,br_sum,modeZ]
  refine sum_congr rfl fun x _ => ?_
  rw [br_summed,Fintype.sum_eq_single x]
  · rw [br_scaled,br_scale,up_dn,smul_smul,sq]
  · intro y hy
    rw [br_scaled,br_scale,up,dn,br_at hy.symm,smul_zero,smul_zero]

theorem wave_field (f : α → ℝ) : br (Mz α) (wave f) = wave f := by
  rw [wave,br_summed,← copies_sz,copies]
  refine sum_congr rfl fun x _ => ?_
  rw [br_scaled,br_sum,Fintype.sum_eq_single x]
  · rw [show place x sz = az x from rfl,az_up]
  · intro y hy; rw [up,br_at hy]

omit [Fintype ι] [DecidableEq ι] in
theorem two_sum [Fintype κ] [DecidableEq κ] (x y : κ) (h : x ≠ y) (F : κ → Mat ι)
    (he : ∀ i, i ≠ x → i ≠ y → F i = 0) : ∑ i, F i = F x + F y := by
  rw [← add_sum_erase _ _ (mem_univ x),sum_eq_single y]
  · exact fun i hi hiy => he _ (mem_erase.mp hi).1 hiy
  · exact fun hy => (hy (mem_erase.mpr ⟨h.symm,mem_univ _⟩)).elim

def jump (x y : α) := (up y - up x)*pair x y

theorem wave_swap {x y : α} (h : x ≠ y) (f : α → ℝ) :
    br (pair x y) (wave f) = ((f x-f y:ℝ):ℂ) • jump x y := by
  rw [wave,br_summed,two_sum x y h]
  · have hy : pair x y * up y = up x * pair x y := by
      rw [← swap_op x y,swap_up]
    rw [br_scaled,br_scaled,br,br,swap_up,hy,jump,Matrix.sub_mul,
      Complex.ofReal_sub,sub_smul]
    simp only [smul_sub]
    abel
  · intro i hx hy
    rw [br_scaled,br,up,swap_place,Equiv.swap_apply_of_ne_of_ne hx hy,sub_self,smul_zero]

theorem jump_outside {x y i : α} (hx : i ≠ x) (hy : i ≠ y) :
    br (jump x y) (dn i) = 0 := by
  have he : pair x y * dn i = dn i * pair x y := by
    rw [dn,swap_place,Equiv.swap_apply_of_ne_of_ne hx hy]
  have hu : Commute (up x) (dn i) := place_commute hx.symm _ _
  have hv : Commute (up y) (dn i) := place_commute hy.symm _ _
  exact sub_eq_zero.mpr (((hv.sub_left hu).mul_left he).eq)

theorem jump_swap (x y : α) : jump y x = -jump x y := by
  rw [jump,jump,swap_op,← neg_sub,neg_mul]

end Dyson.Bloch
