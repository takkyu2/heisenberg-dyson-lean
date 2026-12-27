module
public import Dyson.Bloch.Extremum

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

namespace Reflect
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : Finset (RM α)} {n k : ℕ} {x : RM α} {l : List (RM α)}

theorem Maximal.filled (h : Maximal s (2*n) (block x k ++ l)) (hn : n ≤ k) :
    Maximal s (2*n) (block x (2*n)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [block_add,List.append_assoc] at h
  have he := h.mirror (block_len _ _)
  rw [block_rev,← block_add,← two_mul] at he
  exact he

theorem Maximal.stretch {k : ℕ} {l : List (RM α)} (h : Maximal s (2*n) (block x k ++ l)) (hk : 0 < k) :
    Maximal s (2*n) (block x (2*n)) := by
  by_cases ht : n ≤ k
  · exact h.filled ht
  obtain ⟨v,hv⟩ := h.enlarge (by rw [block_len]; omega)
  rw [block_rev,← block_add] at hv
  exact hv.stretch (by omega)
termination_by n-k
decreasing_by omega

theorem Maximal.pure (h : Maximal s (2*n) l) (hn : 0 < n) :
    ∃ x, Maximal s (2*n) (block x (2*n)) := by
  cases l with
  | nil => have := h.length; simp at this; omega
  | cons x l =>
    have ht : Maximal s (2*n) ([x]++l) := h
    obtain ⟨v,hv⟩ := ht.enlarge (by simp; omega)
    have he : rev [x] ++ [x] = block xᵀ 1 := by simp [rev]
    rw [he] at hv
    exact ⟨xᵀ,hv.stretch (by decide)⟩

theorem holder (l : List (RM α)) (hn : 0 < n) (hl : l.length = 4*n) :
    (4*n:ℕ) * trace l.prod ≤ total (2*n) l := by
  let s := l.toFinset ∪ (l.map Matrix.transpose).toFinset
  have h : valid s l := by
    intro x hx
    exact ⟨mem_union_left _ (List.mem_toFinset.mpr hx),
      mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))⟩
  have he : l.length = 2*(2*n) := by omega
  obtain ⟨v,hv,ht⟩ := choose_max h he
  obtain ⟨x,hx⟩ := hv.pure hn
  have ha := ht.trans (hx.max _ hv.allowed hv.length)
  rw [score_block,score,← he,hl] at ha
  exact sub_nonpos.mp ha

def copy (l : List (RM α)) (r : ℕ) := (List.replicate r l).flatten

omit [Fintype α] [DecidableEq α] in
@[simp] theorem copy_length (l : List (RM α)) (r : ℕ) :
    (copy l r).length = r*l.length := by
  induction r with
  | zero => simp [copy]
  | succ r ih =>
    rw [show copy l (r+1) = l++copy l r by simp [copy,List.replicate_succ],
      List.length_append,ih,Nat.succ_mul,add_comm]

theorem copy_prod (l : List (RM α)) (r : ℕ) : (copy l r).prod = l.prod^r := by
  induction r with
  | zero => simp [copy]
  | succ r ih =>
    rw [show copy l (r+1) = l++copy l r by simp [copy,List.replicate_succ],
      List.prod_append,ih,pow_succ']

theorem copy_total (l : List (RM α)) (r m : ℕ) :
    total m (copy l r) = r * total m l := by
  induction r with
  | zero => simp [copy,total]
  | succ r ih =>
    rw [show copy l (r+1) = l++copy l r by simp [copy,List.replicate_succ],
      total_append,ih,Nat.cast_succ]; ring

theorem power (hl : l.length = 4*n) (hn : 0 < n) {r : ℕ} (hr : 0 < r) :
    l.length * trace (l.prod^r) ≤ total (2*(r*n)) l := by
  have he := holder (copy l r) (mul_pos hr hn) (by rw [copy_length,hl]; ring)
  rw [copy_prod,copy_total,show 4*(r*n) = r*l.length by rw [hl]; ring,
    Nat.cast_mul,mul_assoc] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem hilbert (hl : l.length = 4*n) (hn : 0 < n) {r : ℕ} (hr : 0 < r) :
    l.length * trace ((l.prod^r)*(l.prod^r)ᵀ) ≤ total (2*(2*r*n)) l := by
  have he := holder (copy l r ++ rev (copy l r)) (mul_pos (by positivity : 0 < 2*r) hn)
    (by rw [List.length_append,rev_len,copy_length,hl]; ring)
  rw [List.prod_append,rev_prod,copy_prod,total_append,total_rev,copy_total,
    show 4*(2*r*n) = (2*r)*l.length by rw [hl]; ring,Nat.cast_mul,mul_assoc] at he
  rw [Nat.cast_mul,Nat.cast_two] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<r by positivity)
  linarith

end Reflect

end Dyson.Bloch
