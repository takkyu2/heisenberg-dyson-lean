module
public import Dyson.Core.Symmetric.Phase
public import Dyson.Core.FreeEnergy.Complex

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}

structure Stage (P U : Mat α) : Prop where
  p : star P = P
  u : star U = U
  e : P*P = P
  c : Commute P U

def Chain (P U : Mat α) (k : ℕ) (A : Mat α) :=
  ∃ l : List (Mat α), l.length = k ∧ l.prod = A ∧
    ∀ X ∈ l, ∃ W : Mat α, W ∈ unitaryGroup α ℂ ∧ X = P*U*W

def bill (P U : Mat α) (n : ℕ) := (trace (P*U^(4*n))).re

theorem Stage.pow (h : Stage P U) (hk : 0 < k) : (P*U)^k = P*U^k := by
  rw [h.c.mul_pow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : P^(k+1) = P := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,ih (by omega),h.e]
  rw [he]

theorem Stage.pay (h : Stage P U) (hn : 0 < n) (hw : W ∈ unitaryGroup α ℂ) :
    Reflect.pay (2*n) (P*U*W) = bill P U n := by
  have hh : (P*U)ᴴ = P*U := by
    rw [← Matrix.star_eq_conjTranspose,star_mul,h.p,h.u,h.c.eq]
  rw [Reflect.pay,conjTranspose_mul,← mul_assoc,mul_assoc (P*U),← Matrix.star_eq_conjTranspose,
    mem_unitaryGroup_iff.mp hw,mul_one,hh,← sq,← pow_mul,show 2*(2*n)=4*n by ring,
    h.pow (by omega)]
  rfl

theorem Chain.extend (ha : Chain P U k A) (hw : W ∈ unitaryGroup α ℂ) :
    Chain P U (k+1) (A*(P*U*W)) := by
  obtain ⟨l,hl,he,hf⟩ := ha
  refine ⟨l ++ [P*U*W],by simp [hl],by simp [he],?_⟩
  intro X hx
  rcases List.mem_append.mp hx with hx|hx
  · exact hf X hx
  · exact ⟨W,hw,List.mem_singleton.mp hx⟩

theorem Stage.start (h : Stage P U) (hk : 0 < k) (hw : W ∈ unitaryGroup α ℂ) :
    Chain P U k (P*U^k*W) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h0 : Chain P U k ((P*U)^k) := by
    refine ⟨List.replicate k (P*U),by simp,by simp,?_⟩
    intro X hx
    exact ⟨1,one_mem _,by rw [mul_one]; exact (List.mem_replicate.mp hx).2⟩
  rw [← h.pow hk,pow_succ,mul_assoc]
  exact h0.extend hw

theorem Chain.upper (ha : Chain P U (4*n) A) (h : Stage P U) (hn : 0 < n) :
    (trace (A*P)).re ≤ bill P U n := by
  obtain ⟨l,hl,rfl,hf⟩ := ha
  have hp : P*l.prod = l.prod := by
    cases l with
    | nil => simp at hl; omega
    | cons X l =>
      obtain ⟨W,hw,rfl⟩ := hf X (by simp)
      rw [List.prod_cons,← mul_assoc,← mul_assoc,← mul_assoc,h.e]
  rw [trace_mul_comm,hp]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(4*n:ℕ) by positivity)
  refine (Reflect.holder l hn hl).trans_eq ?_
  have he : l.map (Reflect.pay (2*n)) = l.map (fun _ => bill P U n) := by
    apply List.map_congr_left
    intro X hx
    obtain ⟨W,hw,rfl⟩ := hf X hx
    exact h.pay hn hw
  simp [Reflect.total,he,hl]

theorem Chain.absolute (ha : Chain P U (4*n) A) (h : Stage P U) (hn : 0 < n) :
    |(trace (A*P)).re| ≤ bill P U n := by
  refine abs_le.mpr ⟨?_,ha.upper h hn⟩
  have hh : Chain P U (4*n) (-A) := by
    obtain ⟨l,hl,rfl,hf⟩ := ha
    cases l with
    | nil => simp at hl; omega
    | cons X l =>
      obtain ⟨W,hw,rfl⟩ := hf X (by simp)
      refine ⟨-(P*U*W) :: l,hl,by simp,?_⟩
      intro X hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨-W,by rw [mem_unitaryGroup_iff,star_neg,neg_mul_neg,mem_unitaryGroup_iff.mp hw],
          (mul_neg _ _).symm⟩
      · exact hf X (List.mem_cons_of_mem _ hx)
  simpa only [neg_mul,trace_neg,Complex.neg_re,neg_le] using hh.upper h hn

theorem Stage.nonneg (h : Stage P U) (hn : 0 < n) : 0 ≤ bill P U n :=
  (abs_nonneg _).trans ((h.start (by omega : 0 < 4*n)
    (show (1:Mat α) ∈ unitaryGroup α ℂ from one_mem _)).absolute h hn)

end Dyson.Core.Window
