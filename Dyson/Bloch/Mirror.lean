module
public import Dyson.Bloch.Diagonal

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

namespace Reflect
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

def rev (l : List (RM α)) := (l.map Matrix.transpose).reverse
def block (x : RM α) (k : ℕ) := (List.replicate k [x,xᵀ]).flatten
def pay (m : ℕ) (x : RM α) := trace ((x*xᵀ)^m)
def total (m : ℕ) (l : List (RM α)) := (l.map (pay m)).sum
def score (m : ℕ) (l : List (RM α)) := (2*m:ℕ) * trace l.prod - total m l

omit [Fintype α] [DecidableEq α] in
@[simp] theorem rev_append (l r : List (RM α)) : rev (l++r) = rev r ++ rev l := by simp [rev]

@[simp] theorem rev_prod (l : List (RM α)) : (rev l).prod = l.prodᵀ := by
  induction l with
  | nil => simp [rev]
  | cons x l ih =>
    rw [show x::l = [x]++l by rfl,rev_append,List.prod_append,ih,List.prod_append,transpose_mul]
    simp [rev]

omit [Fintype α] [DecidableEq α] in
@[simp] theorem rev_len (l : List (RM α)) : (rev l).length = l.length := by simp [rev]

omit [Fintype α] [DecidableEq α] in
theorem block_add (x : RM α) (j k : ℕ) : block x (j+k) = block x j ++ block x k := by
  simp only [block,List.replicate_add,List.flatten_append]

omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_zero (x : RM α) : block x 0 = [] := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_one (x : RM α) : block x 1 = [x,xᵀ] := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_len (x : RM α) (k : ℕ) : (block x k).length = 2*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [block_add, List.length_append,ih,block_one]; simp; omega

omit [Fintype α] [DecidableEq α] in
@[simp] theorem block_rev (x : RM α) (k : ℕ) : rev (block x k) = block x k := by
  induction k with
  | zero => simp [rev]
  | succ k ih =>
    rw [block_add,rev_append,ih,← block_add,add_comm k,block_add]
    simp [rev]

@[simp] theorem block_prod (x : RM α) (k : ℕ) : (block x k).prod = (x*xᵀ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [block_add,List.prod_append,ih,block_one,pow_succ]; simp

theorem pay_rev (m : ℕ) (x : RM α) : pay m xᵀ = pay m x := by
  unfold pay
  rw [transpose_transpose]
  cases m with
  | zero => simp
  | succ m =>
    have he (k : ℕ) : x*(xᵀ*x)^k = (x*xᵀ)^k*x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,pow_succ,← mul_assoc,ih]
        simp only [mul_assoc]
    rw [pow_succ',mul_assoc,he,trace_mul_comm,mul_assoc,pow_succ]

theorem total_rev (m : ℕ) (l : List (RM α)) : total m (rev l) = total m l := by
  simp [total,rev,List.map_reverse,Function.comp_def,pay_rev]

theorem total_append (m : ℕ) (l r : List (RM α)) :
    total m (l++r) = total m l + total m r := by simp [total]

theorem total_block (m : ℕ) (x : RM α) (k : ℕ) : total m (block x k) = (2*k:ℕ)*pay m x := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [block_add,total_append,ih,block_one]
    simp [total,pay_rev]
    ring

theorem score_block (m : ℕ) (x : RM α) : score m (block x m) = 0 := by
  rw [score,total_block,block_prod,pay,sub_self]

theorem score_rotate (m : ℕ) (l r : List (RM α)) : score m (l++r) = score m (r++l) := by
  simp only [score,List.prod_append,total_append]
  rw [trace_mul_comm,add_comm (total m l)]

omit [DecidableEq α] in
theorem trace_cs (A B : RM α) :
    2 * trace (A*B) ≤ trace (A*Aᵀ) + trace (B*Bᵀ) := by
  have ht : trace (B*Bᵀ) = trace (Bᵀ*B) := trace_mul_comm _ _
  rw [ht]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (A i j-B j i)]

theorem score_cs (m : ℕ) (l r : List (RM α)) :
    2 * score m (l++r) ≤ score m (l++rev l) + score m (r++rev r) := by
  simp only [score,List.prod_append,rev_prod,total_append,total_rev]
  linarith [mul_le_mul_of_nonneg_left (trace_cs l.prod r.prod) (Nat.cast_nonneg (α := ℝ) (2*m))]

end Reflect

end Dyson.Bloch
