module
public import Dyson.Bloch.SumRule

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Angular

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev RM (α : Type) := Matrix α α ℝ

structure Ortho (F : RM α) : Prop where
  rows : ∀ i j, (∑ x, F i x * F j x) = if i = j then 1 else 0
  cols : ∀ x y, (∑ i, F i x * F i y) = if x = y then 1 else 0

theorem Ortho.unit {F : RM α} (h : Ortho F) (i) : ∑ x, (F i x)^2 = 1 := by
  simpa [sq] using h.rows i i

theorem Ortho.translate {F : RM α} (h : Ortho F) (e : Equiv.Perm α) :
    Ortho (Matrix.of fun i j => F i (e j)) where
  rows i j := (Equiv.sum_comp e (fun x => F i x * F j x)).trans (h.rows i j)
  cols x y := by simp only [of_apply,h.cols,Equiv.apply_eq_iff_eq]

theorem Ortho.parseval {F : RM α} (h : Ortho F) (g : α → ℝ) :
    ∑ i, (∑ x, F i x * g x)^2 = ∑ x, (g x)^2 := by
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have he (y) : ∑ i, F i x * g x * (F i y * g y) =
      (if x = y then 1 else 0) * (g x*g y) := by
    rw [← h.cols,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp [he]

def down (α : Type) [Fintype α] [DecidableEq α] := ∑ x : α, dn x * up x

theorem down_eq (α : Type) [Fintype α] [DecidableEq α] :
    down α = (((Fintype.card α:ℝ)/2 : ℝ):ℂ) • (1:Op α) - Mz α := by
  simp only [down,local_down,sum_sub_distrib,sum_const,card_univ,
    ← copies_sz,copies,az,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  push_cast
  rw [← mul_div_assoc,mul_one]

theorem Ortho.occupation {F : RM α} (h : Ortho F) :
    ∑ i, star (wave (F i)) * wave (F i) = down α := by
  simp only [wave_star]
  simp only [wave,Finset.sum_mul]
  simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_smul,← Complex.ofReal_mul,← Complex.ofReal_sum,h.cols]
  simp

variable {L : ℕ} [NeZero L]

def shift (f : Site L → ℝ) (x i : Site L) := f (x+i)

theorem shift_Z {f : Site L → ℝ} (hf : ∑ x, (f x)^2 = 1) :
    ∑ a, modeZ (shift f a) = Mz (Site L) + Mz (Site L) := by
  unfold modeZ shift
  rw [sum_comm,← copies_sz,copies,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : (∑ a, (f (a+i))^2) = 1 := (Equiv.sum_comp (Equiv.addRight i)
    (fun a => (f a)^2)).trans hf
  rw [← Finset.sum_smul]
  simp only [← Complex.ofReal_pow,← Complex.ofReal_sum,he,Complex.ofReal_one,one_smul]
  rfl

theorem shift_strain (f : Site L → ℝ) (x : Site L) : strain (shift f x) = strain f := by
  let e := Equiv.prodCongr (Equiv.addLeft x) (Equiv.refl (Fin 3))
  unfold strain
  simpa [e,tip,shift,add_assoc] using Equiv.sum_comp e (fun b : Edge L =>
    (f b.1 - f (tip b))^2)

end Dyson.Bloch
