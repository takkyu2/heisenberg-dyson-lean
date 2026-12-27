module
public import Dyson.Core.Pass.Flow

/-! Discrete time and reversal. The slack in each energy inequality
will be bounded separately for the exchange approximation. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass
open Finset Matrix Dyson.Core.Geometry Network

variable {L : ℕ} [NeZero L]

def Dissipates (p e : ℝ) (B : Finset (Site L)) (K : M (Site L)) :=
  ∀ v, Bounded v → p * dirichlet B v ≤ norm2 v - norm2 (Kᵀ *ᵥ v) + e

structure Transition (p e : ℝ) (B C : Finset (Site L)) (K : M (Site L)) : Prop where
  flow : Flow B C K
  pos : 0 ≤ e
  left : Dissipates p e B K
  right : Dissipates p e C Kᵀ

theorem Transition.back {p e : ℝ} {B C : Finset (Site L)} {K : M (Site L)}
    (h : Transition p e B C K) : Transition p e C B Kᵀ :=
  ⟨h.flow.transpose,h.pos,h.right,by rw [transpose_transpose]; exact h.left⟩

structure Track (L : ℕ) where
  state : ℕ → Finset (Site L)
  kernel : ℕ → M (Site L)
  debit : ℕ → ℝ

namespace Track
variable (a : Track L) {p : ℝ} {N t n u : ℕ}

def Valid (p : ℝ) (N : ℕ) :=
  ∀ t < N, Transition p (a.debit t) (a.state t) (a.state (t+1)) (a.kernel t)

def pipe (t : ℕ) : ℕ → M (Site L)
  | 0 => 1
  | n+1 => pipe t n * a.kernel (t+n)

def back (N : ℕ) : Track L where
  state t := a.state (N-t)
  kernel t := (a.kernel (N-1-t))ᵀ
  debit t := a.debit (N-1-t)

def loss (N : ℕ) := ∑ i ∈ range N, a.debit i

theorem pipe_front (t n : ℕ) : a.pipe t (n+1) = a.kernel t * a.pipe (t+1) n := by
  induction n with
  | zero => simp [pipe]
  | succ n ih =>
    rw [pipe,ih,pipe,Matrix.mul_assoc,show t+1+n = t+(n+1) by omega]

theorem pipe_split (t n k : ℕ) :
    a.pipe t (n+k) = a.pipe t n * a.pipe (t+n) k := by
  induction k with
  | zero => simp [pipe]
  | succ k ih => rw [← Nat.add_assoc,pipe,ih,pipe,Matrix.mul_assoc,Nat.add_assoc]

theorem cut (ht : t ≤ N) : a.pipe 0 N = a.pipe 0 t * a.pipe t (N-t) := by
  have he := a.pipe_split 0 t (N-t)
  rwa [Nat.add_sub_of_le ht,zero_add] at he

theorem turn (ht : t+n ≤ N) :
    (a.back N).pipe t n = (a.pipe (N-t-n) n)ᵀ := by
  induction n with
  | zero => simp [pipe]
  | succ n ih =>
    rw [pipe,ih (by omega),pipe_front,transpose_mul]
    simp only [back]
    rw [show N-t-(n+1)+1=N-t-n by omega,show N-1-(t+n)=N-t-(n+1) by omega]

theorem reverse (N : ℕ) : (a.back N).pipe 0 N = (a.pipe 0 N)ᵀ := by
  simpa using a.turn (show 0+N ≤ N by omega)

omit [NeZero L] in
theorem back_loss (N : ℕ) : (a.back N).loss N = a.loss N := by
  rw [loss,loss,← Finset.sum_range_reflect a.debit N]
  apply sum_congr rfl
  intro i _
  simp only [back]

variable {a}

theorem Valid.reverse (h : a.Valid p N) : (a.back N).Valid p N := by
  intro t ht
  simp only [back]
  rw [show N-t = N-1-t+1 by omega,show N-(t+1)=N-1-t by omega]
  exact (h _ (by omega)).back

theorem Valid.flow (h : a.Valid p N) (ht : t+n ≤ N) :
    Flow (a.state t) (a.state (t+n)) (a.pipe t n) := by
  induction n with
  | zero => rw [pipe,Nat.add_zero]; exact Flow.one _
  | succ n ih =>
    rw [pipe,← Nat.add_assoc]
    exact (ih (by omega)).seq (h _ (by omega)).flow

theorem Valid.prefix (h : a.Valid p N) (ht : t ≤ N) :
    Flow (a.state 0) (a.state t) (a.pipe 0 t) := by
  simpa using h.flow (show 0+t ≤ N by omega)

theorem Valid.suffix (h : a.Valid p N) (ht : t ≤ N) :
    Flow (a.state t) (a.state N) (a.pipe t (N-t)) := by
  simpa only [Nat.add_sub_of_le ht] using h.flow (show t+(N-t) ≤ N by omega)

theorem Valid.loss_pos (h : a.Valid p N) : 0 ≤ a.loss N :=
  sum_nonneg fun i hi => (h i (mem_range.mp hi)).pos

theorem Valid.sum_debit (h : a.Valid p N) (ht : t+n ≤ N) :
    ∑ i ∈ range n, a.debit (t+i) ≤ a.loss N := by
  rw [← sum_image (add_right_injective t).injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => (h i (mem_range.mp hi)).pos)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (by have := mem_range.mp hj; omega)

end Track
end Dyson.Core.Pass
