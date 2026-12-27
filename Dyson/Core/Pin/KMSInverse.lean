module
public import Dyson.Core.Pin.KMS

@[expose] public section
noncomputable section
namespace Dyson.Core.Pin
open Finset Matrix Network Exposure HalfPlane Ports
open scoped Classical

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {a : Board α} {B S : Finset α} {x y : α} {z : ℝ} {d : Trial α Ω}

open Angular Quantum

variable (π : Equiv.Perm α)

theorem blind_cut (h : Candidate a ∅ B) (z : ℝ) :
    (1-z • arrow a) * blind B = blind B * op B z (arrow a) := by
  rw [op,remain,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
  congr 2
  ext i j
  rw [blind_left,blind_right]
  by_cases hi : i ∈ B
  · by_cases hj : a.2 i = j
    · subst j; simp [hi,h.stays _ hi]
    simp [hi,arrow,hj]
  simp [hi]

theorem inverse_cut (h : Candidate a ∅ B) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    (1-z • arrow a) * res B z (arrow a) = blind B := by
  rw [res,← mul_assoc,blind_cut h,mul_assoc,Matrix.mul_nonsing_inv _
    (op_det hz (arrow_routing _).submarkov _),mul_one]

def pointed (π : Equiv.Perm α) (z : ℝ) (x y : α) :=
  ∑ B, part z (move π) B * res B z (route π) x y

theorem pointed_step (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    pointed π z x y - z * pointed π z (π x) y =
      ∑ B, part z (move π) B * blind B x y := by
  rw [pointed,pointed,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : Candidate (move π) ∅ B
  · have he := congrArg (fun A => A x y) (inverse_cut h hz)
    simp only [arrow_move,Matrix.sub_mul,Matrix.smul_mul,one_mul,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul] at he
    have hf : (route π * res B z (route π)) x y = res B z (route π) (π x) y := by
      rw [Matrix.mul_apply]; simp [route,ite_mul]
    rw [hf] at he
    rw [← he]; ring
  simp [part,coeff,mark,h]

theorem total_part (z : ℝ) :
    ∑ B, part z (move π) B = ∑ S, draw z univ S * factor π S := by
  simpa [roll,extra_form,move,Exposure.colour] using part_sum z (move π) (fun _ => 1)

theorem blind_part (z : ℝ) (x y : α) :
    (∑ B, part z (move π) B * blind B x y) = if x = y then chargeAt π z x else 0 := by
  rw [part_sum z (move π) (fun B => blind B x y)]
  by_cases he : x = y
  · subst y
    simp only [roll,powerset_univ,extra_form,move,empty_union,Exposure.colour,
      covered,captured,mem_filter,mem_univ,true_and,blind_eq,diagonal_apply_eq,↓reduceIte,
      chargeAt_eq,Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    have hh := factor_insert π S x
    by_cases hb : Blocked π S x <;> simp only [hb,↓reduceIte] at hh ⊢ <;>
      linear_combination -draw z univ S * hh
  simp [roll,blind_eq,he]

theorem C_eq (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) : C π z x y = pointed π z x y := by
  let f := fun i => C π z i y - pointed π z i y
  have he (i) : f i = z * f (π i) := by
    have h := pointed_step π hz i y
    rw [blind_part] at h
    unfold f
    linear_combination kms π z i y - h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => |f j|) ⟨x,mem_univ x⟩
  suffices h : |f i| = 0 by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hi x (mem_univ _)).trans h.le))
  by_contra hh
  have hlt := mul_lt_of_lt_one_left (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hh)) hz.2
  apply (lt_irrefl |f i|)
  apply lt_of_le_of_lt _ hlt
  conv_lhs => rw [he i,abs_mul,abs_of_nonneg hz.1]
  exact mul_le_mul_of_nonneg_left (hi _ (mem_univ _)) hz.1

theorem C_diag (hz : 0 ≤ z) (x : α) : C π z x x ≤ (trace (W π z)).re := by
  have hh : raise * lower = diagonal (fun b => if b then 1 else 0 : Bool → ℂ) := by
    ext i j; cases i <;> cases j <;> norm_num [Matrix.mul_apply,raise,lower,diagonal_apply]
  have hf := trace_diag π z (fun _ => 1)
  simp only [diagonal_one,one_mul] at hf
  rw [C,← map_mul,hh,place_diag,trace_diag,hf,Complex.re_sum,Complex.re_sum]
  refine sum_le_sum fun σ _ => ?_
  by_cases h : paint (plain π) σ = σ <;> cases σ x <;>
    simp [h,← Complex.ofReal_pow]
  positivity

def Pure (d : Trial α Ω) := ∀ r, (d.wire r).1 = ∅

theorem Pure.move {d : Trial α Ω} (hp : Pure d) (r : Ω) :
    d.wire r = Exposure.move (d.wire r).2 := Prod.ext (hp r) rfl

theorem field_res (hp : Pure d) (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : α) :
    Ports.count d z ∅ (fun r B => res B z (fieldKernel d r B) x y) =
      ∑ r, d.wt r * C (d.wire r).2 z x y := by
  rw [replace_res d hz,count_part,sum_comm]
  simp only [← Finset.mul_sum,C_eq _ hz,pointed]
  refine sum_congr rfl fun r _ => ?_
  conv_lhs => rw [hp.move r,arrow_move]

theorem field_total (hp : Pure d) (z : ℝ) :
    Ports.count d z ∅ (fun _ _ => 1) = ∑ r, d.wt r * (trace (W (d.wire r).2 z)).re := by
  rw [count_part,sum_comm]
  simp only [mul_one,← Finset.mul_sum,trace_W,Complex.ofReal_re]
  refine sum_congr rfl fun r _ => ?_
  conv_lhs => rw [hp.move r,total_part]

end Dyson.Core.Pin
