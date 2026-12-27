module
public import Dyson.Core.Ergodic.Limit

@[expose] public section
noncomputable section
namespace Dyson.Core.Process
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry MeasureTheory
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L j n k m q : ℕ} [NeZero L] [NeZero k] [NeZero q]
variable {s h t : ℝ} {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}

def bin (k : ℕ) [NeZero k] (i : Fin n) : Fin k :=
  if h : k ∣ n then (i.cast (Nat.mul_div_cancel' h).symm).divNat else 0

theorem bin_eq (i : Fin n) (h : k ∣ n) :
    (bin k i).val = i.val / (n/k) := by
  rw [bin,dite_eq_left h];rfl

theorem bin_mul (i : Fin (k*m)) : bin k i = i.divNat := by
  apply Fin.ext
  rw [bin_eq i (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (NeZero.pos k)]
  rfl

theorem bin_comp (h : k ∣ q) (h' : q ∣ n) (i : Fin n) :
    bin k (bin q i) = bin k i := by
  have he : n/q * (q/k) = n/k := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos k)
    rw [mul_left_comm,Nat.mul_div_cancel' h,mul_comm,Nat.mul_div_cancel' h',
      Nat.mul_div_cancel' (h.trans h')]
  apply Fin.ext
  rw [bin_eq _ h,bin_eq _ h',bin_eq _ (h.trans h'),Nat.div_div_eq_div_mul,he]

def combine (k : ℕ) [NeZero k] (u : Signals n ι) : Signals k ι :=
  u.image (fun i => (bin k i.1,i.2))

theorem combine_mem (u : Signals n ι) (a : Fin k × ι) :
    a ∈ combine k u ↔ ∃ j : Fin n, (j,a.2) ∈ u ∧ bin k j = a.1 := by
  rcases a with ⟨i,e⟩
  simp [combine]

theorem combine_comp (h : k ∣ q) (h' : q ∣ n) (u : Signals n ι) :
    combine k (combine q u) = combine k u := by
  unfold combine
  rw [image_image]
  simp only [Function.comp_def,bin_comp h h']

theorem combine_pull (f : ι → α) (u : Signals n α) :
    combine k (pull f u) = pull f (combine k u) := by
  ext i
  rw [pull_mem,combine_mem,combine_mem]
  simp only [pull_mem]

def logs (k : ℕ) [NeZero k] (x : Sheet ι n) := pending (bin k) x n

theorem logs_mul (x : Sheet ι (k*m)) : logs k x = record x := by
  rw [logs,show (bin k : Fin (k*m) → Fin k) = Fin.divNat from funext bin_mul];rfl

theorem combine_logs (h : k ∣ q) (h' : q ∣ n) (x : Sheet ι n) :
    combine k (logs q x) = logs k x := by
  apply Finset.ext
  intro a
  rw [combine_mem]
  simp only [logs,pending,mem_filter,mem_univ,true_and,Fin.isLt]
  constructor
  · rintro ⟨j,⟨i,hi,hx⟩,hj⟩
    exact ⟨i,by rw [← bin_comp h h',hi,hj],hx⟩
  rintro ⟨i,hi,hx⟩
  exact ⟨_,⟨i,rfl,hx⟩,(bin_comp h h' _).trans hi⟩

end Dyson.Core.Process
