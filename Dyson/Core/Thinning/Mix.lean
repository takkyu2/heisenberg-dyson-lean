module
public import Dyson.Core.Thinning.Regular

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}
variable {R K : Reg α} {G G' : Op α} {π τ : Perm α} {P₀ T₀ : Finset α}

def avgShift (P : Finset α) :=
  (Fintype.card (Local P):ℝ)⁻¹ • ∑ f : Local P, shift f.val

def tagger (P : Finset α) (k : ℕ) :=
  ((P.card:ℝ)^k)⁻¹ • ∑ t : Tuple P k, avgShift (tags t)

theorem avg_ok (P : Finset α) : Good (avgShift P) :=
  (Good.sum fun _ _ => shift_good _).scale (by positivity)

theorem tag_ok (P : Finset α) (k : ℕ) : Good (tagger P k) :=
  (Good.sum fun _ _ => avg_ok _).scale (by positivity)

theorem tag_induces (P : Finset α) (k : ℕ) : Induces (tagger P k) (Q P k) :=
  (Induces.sum (fun _ _ => (Induces.sum fun _ _ => shift_induces _).scale _)).scale _

theorem avg_cond (P : Finset α) (i j : Perm α) {x : ℝ}
    (h : ∀ f : Local P, b * shift f.val i j ≤ x) :
    b * avgShift P i j ≤ x := by
  rw [avgShift,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => h f) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem tag_cond (hP : 0 < P₀.card) (k : ℕ) (i j : Perm α) {x : ℝ}
    (h : ∀ f : Local P₀, b * shift f.val i j ≤ x) :
    b * tagger P₀ k i j ≤ x := by
  rw [tagger,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ =>
    avg_cond (tags t) i j (fun f => h ⟨f.val,group_sub f (tags_subset t)⟩)))
    (by positivity)).trans_eq ?_
  simp only [Tuple,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_pow,inv_mul_cancel_left₀ (by positivity : (P₀.card:ℝ)^k ≠ 0)]

theorem tag_comm (P : Finset α) (k : ℕ) (h : ∀ f : Local P, Commute K (shift f.val)) :
    Commute K (tagger P k) := by
  apply Commute.smul_right
  apply Commute.sum_right
  intro t _
  apply Commute.smul_right
  apply Commute.sum_right
  intro f _
  exact h ⟨f.val,group_sub f (tags_subset t)⟩

theorem tag_disjoint (hd : Disjoint P₀ T₀) (k : ℕ) : Commute (tagger P₀ k) (tagger T₀ k) :=
  tag_comm T₀ k fun g => (tag_comm P₀ k fun f => (shift_away f g hd).symm).symm

theorem tag_support (P : Finset α) (k : ℕ) (i j : Perm α)
    (h : tagger P k i j ≠ 0) : ∃ f : Local P, i = f.val * j := by
  by_contra! hn
  have he (t : Tuple P k) (f : Local (tags t)) : shift f.val i j = 0 :=
    ite_eq_right (hn ⟨f.val,group_sub f (tags_subset t)⟩)
  apply h
  simp only [tagger,avgShift,Matrix.smul_apply,Matrix.sum_apply,he,sum_const_zero,smul_zero]

end Dyson.Core.Thinning
