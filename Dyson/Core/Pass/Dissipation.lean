module
public import Dyson.Core.Pass.Track

/-! Forward smoothing and the energy budget for the backward test. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass.Track
open Finset Matrix Dyson.Core.Geometry Network

variable {L : ℕ} [NeZero L] (a : Track L) {N t n : ℕ} {p z : ℝ}
variable {x : Site L} {v : Site L → ℝ}

def spread (x : Site L) (t : ℕ) : Site L → ℝ := (a.pipe 0 t) x

def pull (N : ℕ) (v : Site L → ℝ) (t : ℕ) : Site L → ℝ := a.pipe t (N-t) *ᵥ v

theorem advance (x : Site L) (t : ℕ) :
    a.spread x (t+1) = (a.kernel t)ᵀ *ᵥ a.spread x t := by
  rw [spread,spread,pipe,zero_add,row_product]

theorem retreat (ht : t < N) (v : Site L → ℝ) :
    a.pull N v t = a.kernel t *ᵥ a.pull N v (t+1) := by
  rw [pull,pull,show N-t = N-(t+1)+1 by omega,pipe_front,Matrix.mulVec_mulVec]

theorem pairing (ht : t ≤ N) (x : Site L) (v : Site L → ℝ) :
    a.spread x t ⬝ᵥ a.pull N v t = (a.pipe 0 N *ᵥ v) x := by
  rw [a.cut ht,← Matrix.mulVec_mulVec]; rfl

variable {a}

theorem Valid.packet (h : a.Valid p N) (ht : t ≤ N) (hx : x ∉ a.state 0) :
    Packet (a.state t) (a.spread x t) := (h.prefix ht).packet hx

theorem Valid.shrink (h : a.Valid p N) (x : Site L) (ht : t ≤ n) (hn : n ≤ N) :
    norm2 (a.spread x n) ≤ norm2 (a.spread x t) := by
  have he := a.pipe_split 0 t (n-t)
  rw [zero_add,Nat.add_sub_of_le ht] at he
  rw [spread,spread,he,row_product]
  exact (h.flow (show t+(n-t) ≤ N by omega)).transpose.contract _

theorem Valid.smooth (h : a.Valid p N) (x : Site L) (ht : t+n ≤ N) :
    p * ∑ i ∈ range n, dirichlet (a.state (t+i)) (a.spread x (t+i)) ≤
      norm2 (a.spread x t) - norm2 (a.spread x (t+n)) + a.loss N := by
  let f := fun i => norm2 (a.spread x (t+i))
  have hd (i : ℕ) (hi : i ∈ range n) :
      p * dirichlet (a.state (t+i)) (a.spread x (t+i)) ≤ f i - f (i+1) + a.debit (t+i) := by
    have hj : t+i < N := by have := mem_range.mp hi; omega
    have ht := (h _ hj).left (a.spread x (t+i)) (row_bounded (h.prefix hj.le).forward _)
    simp only [f,← Nat.add_assoc,a.advance x (t+i)]
    exact ht
  rw [Finset.mul_sum]
  apply (sum_le_sum hd).trans
  rw [Finset.sum_add_distrib,Finset.sum_range_sub']
  exact add_le_add_right (h.sum_debit ht) _

theorem Valid.pull_test (h : a.Valid p N) (ht : t ≤ N) (hv : Bounded v) :
    Bounded (a.pull N v t) := (h.suffix ht).bounded hv

theorem Valid.pull_mass (h : a.Valid p N) (ht : t ≤ N) (hv : Bounded v) :
    ∑ i, a.pull N v t i ≤ ∑ i, v i := (h.suffix ht).mass (fun _ => (hv _).1)

def testCost (a : Track L) (N : ℕ) (v : Site L → ℝ) (t : ℕ) :=
  dirichlet (a.state t) (a.pull N v t)

theorem Valid.pull_cost (h : a.Valid p N) (hv : Bounded v) :
    p * ∑ i ∈ range N, a.testCost N v (i+1) ≤
      norm2 v - norm2 (a.pipe 0 N *ᵥ v) + a.loss N := by
  let f := fun i => norm2 (a.pull N v i)
  have he (i : ℕ) (hi : i ∈ range N) :
      p * a.testCost N v (i+1) ≤ f (i+1) - f i + a.debit i := by
    have ht := (h _ (mem_range.mp hi)).right _ (h.pull_test (mem_range.mp hi) hv)
    rw [transpose_transpose,← a.retreat (mem_range.mp hi)] at ht
    exact ht
  rw [Finset.mul_sum]
  apply (sum_le_sum he).trans
  rw [Finset.sum_add_distrib,Finset.sum_range_sub]
  simp only [f,pull,tsub_self,pipe,one_mulVec,tsub_zero,loss,le_refl]

theorem Valid.budget (h : a.Valid p N) (hp : 0 ≤ p) (hv : Bounded v)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t+n ≤ N) :
    z * (p * ∑ i ∈ range n, a.testCost N v (t+i+1)) ≤
      2 * energy (a.pipe 0 N) z v + a.loss N := by
  have he : ∑ i ∈ range n, a.testCost N v (t+i+1) ≤
      ∑ i ∈ range N, a.testCost N v (i+1) := by
    rw [← sum_image (f := fun i => a.testCost N v (i+1)) (add_right_injective t).injOn]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => dirichlet_pos _ _)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := mem_range.mp hj; omega)
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left he hp).trans (h.pull_cost hv)) hz.1).trans
  have hd := energy_drop (a.pipe 0 N) hz v
  have hy := mul_le_of_le_one_left h.loss_pos hz.2
  unfold norm2
  linarith

end Dyson.Core.Pass.Track
