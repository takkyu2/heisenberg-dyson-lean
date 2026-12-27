module
public import Dyson.Core.Spectral

@[expose] public section
noncomputable section
namespace Dyson.Core.FreeEnergy
open Dyson.Core Dyson.Core.Quantum Finset Matrix

namespace Reflect
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def rev (l : List (Mat α)) := (l.map Matrix.conjTranspose).reverse
def block (x : Mat α) (k : ℕ) := (List.replicate k [x,xᴴ]).flatten
def pay (m : ℕ) (x : Mat α) := (trace ((x*xᴴ)^m)).re
def total (m : ℕ) (l : List (Mat α)) := (l.map (pay m)).sum
def score (m : ℕ) (l : List (Mat α)) := (2*m:ℕ) * (trace l.prod).re - total m l

omit [Fintype α] [DecidableEq α] in
@[simp] theorem rev_append (l r : List (Mat α)) : rev (l++r) = rev r ++ rev l := by simp [rev]

@[simp] theorem rev_prod (l : List (Mat α)) : (rev l).prod = l.prodᴴ := by
  induction l with
  | nil => simp [rev]
  | cons x l ih =>
    rw [show x::l = [x]++l by rfl,rev_append,List.prod_append,ih,List.prod_append,conjTranspose_mul]
    simp [rev]

omit [Fintype α] [DecidableEq α] in
@[simp] theorem rev_len (l : List (Mat α)) : (rev l).length = l.length := by simp [rev]

omit [Fintype α] [DecidableEq α] in
theorem block_add (x : Mat α) (j k : ℕ) : block x (j+k) = block x j ++ block x k := by
  simp only [block,List.replicate_add,List.flatten_append]

omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_zero (x : Mat α) : block x 0 = [] := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_one (x : Mat α) : block x 1 = [x,xᴴ] := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_len (x : Mat α) (k : ℕ) : (block x k).length = 2*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [block_add, List.length_append,ih,block_one]; simp; omega

omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_rev (x : Mat α) (k : ℕ) : rev (block x k) = block x k := by
  induction k with
  | zero => simp [rev]
  | succ k ih =>
    rw [block_add,rev_append,ih,← block_add,add_comm k,block_add]
    simp [rev]

@[simp] theorem block_prod (x : Mat α) (k : ℕ) : (block x k).prod = (x*xᴴ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [block_add,List.prod_append,ih,block_one,pow_succ]; simp

theorem pay_rev (m : ℕ) (x : Mat α) : pay m xᴴ = pay m x := by
  unfold pay
  rw [conjTranspose_conjTranspose]
  cases m with
  | zero => simp
  | succ m =>
    have he (k : ℕ) : x*(xᴴ*x)^k = (x*xᴴ)^k*x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,pow_succ,← mul_assoc,ih]
        simp only [mul_assoc]
    rw [pow_succ',mul_assoc,he,trace_mul_comm,mul_assoc,pow_succ]

theorem total_rev (m : ℕ) (l : List (Mat α)) : total m (rev l) = total m l := by
  simp [total,rev,List.map_reverse,Function.comp_def,pay_rev]

theorem total_append (m : ℕ) (l r : List (Mat α)) :
    total m (l++r) = total m l + total m r := by simp [total]

theorem total_block (m : ℕ) (x : Mat α) (k : ℕ) : total m (block x k) = (2*k:ℕ)*pay m x := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [block_add,total_append,ih,block_one]
    simp [total,pay_rev]
    ring

theorem score_block (m : ℕ) (x : Mat α) : score m (block x m) = 0 := by
  rw [score,total_block,block_prod,pay,sub_self]

theorem score_rotate (m : ℕ) (l r : List (Mat α)) : score m (l++r) = score m (r++l) := by
  simp only [score,List.prod_append,total_append]
  rw [trace_mul_comm,add_comm (total m l)]

omit [DecidableEq α] in
theorem trace_cs (A B : Mat α) :
    2 * (trace (A*B)).re ≤ (trace (A*Aᴴ)).re + (trace (B*Bᴴ)).re := by
  rw [trace_mul_comm B]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,
    Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg ((A i j).re - (B j i).re), sq_nonneg ((A i j).im + (B j i).im)]

theorem score_cs (m : ℕ) (l r : List (Mat α)) :
    2 * score m (l++r) ≤ score m (l++rev l) + score m (r++rev r) := by
  simp only [score,List.prod_append,rev_prod,total_append,total_rev]
  linarith [mul_le_mul_of_nonneg_left (trace_cs l.prod r.prod) (Nat.cast_nonneg (α := ℝ) (2*m))]

end Reflect

end Dyson.Core.FreeEnergy
