module
public import Dyson.Core.Flight.Powers

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


theorem mono_pos (u : ℝ) (h : 0 ≤ u) (x : ℝ) : Positive u (u*x) (u*x^2) :=
  ⟨h,by positivity,by exact (by ring : (u*x)^2 = u*(u*x^2)).le⟩

theorem Moments.one : Moments (1 : M α) 0 0 := by
  intro i j
  simpa using mono_pos ((1 : M α) i j) (by simp [Matrix.one_apply]; split <;> norm_num) 0

theorem Ticket.one : Ticket (1 : M α) 0 0 0 := by
  refine ⟨.one,.one,by rw [transpose_one];exact .one,?_⟩
  intro i t
  simp [par,Matrix.one_apply,mul_ite]

theorem Ticket.power (h : Ticket K X Y f) (n : ℕ) :
    ∃ g, Ticket (K^n) (driftN K X n) (costN K X Y n) g ∧
      ∑ i, g i ≤ n*∑ i, f i := by
  induction n with
  | zero => exact ⟨0,by simp [driftN,costN,Ticket.one],by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,hh⟩ := ih
    rw [driftN,costN,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ⟨_,hg.chain h,(hg.total h).trans (by gcongr)⟩

theorem Moments.trace (h : Moments K X Y) :
    Positive (Matrix.trace K) (Matrix.trace X) (Matrix.trace Y) :=
  positive_sum (fun i => h i i)

theorem Positive.flipped (h : Positive a b c) : Positive a (-b) c :=
  ⟨h.mass,h.cost,by rw [neg_sq];exact h.sq⟩

theorem Ticket.pair (h : Ticket K X Y f) (k : Ticket P U W g)
    (hk : ∀ i j, K i j ≤ r) (hp : ∀ i j, P i j ≤ r) (hr : 0 ≤ r) :
    trace (Y*P+(2:ℝ) • (X*U)+K*W) ≤ 2*r*((∑ i, f i)+∑ i, g i) := by
  have he (i j : α) : Y i j*P j i + 2*(X i j*U j i) + K i j*W j i ≤
      2*r*Y i j+2*r*W j i := by
    linarith [((h.hm i j).chain (k.hm j i).flipped).cost,
      mul_le_mul_of_nonneg_left (hp j i) (h.hm i j).cost,
      mul_le_mul_of_nonneg_right (hk i j) (k.hm j i).cost]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j
  simp only [trace,diag_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,
    sum_add_distrib,← Finset.mul_sum] at hs ⊢
  apply hs.trans
  rw [sum_comm (f := fun i j => W j i),mul_add]
  gcongr
  · exact h.expense.used _
  · exact k.expense.used _

end Dyson.Core.Flight
