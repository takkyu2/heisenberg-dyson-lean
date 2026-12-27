module
public import Dyson.Core.Window.Step
public import Dyson.Core.Window.Rate

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {X : E → Mat α} {D : E → Finset ι} {f : Finset ι → Mat α}

def tall (A P B : Mat α) := (trace (A*P*B)).re

theorem Stage.push (g : Stage P U) (hw : Commute P W) (A B : Mat α) :
    tall A P (U*W*B) = tall (A*(P*U*W)) P B := by
  have he : P*U*W*P = P*U*W := by
    rw [mul_assoc,← hw.eq,← mul_assoc,mul_assoc P U,← g.c.eq,← mul_assoc,g.e]
  rw [tall,tall,mul_assoc A _ P,he]
  simp only [mul_assoc]

theorem Stage.recur (g : Stage P U) (hw : ∀ e, Commute P (X e)) (A : Mat α) (J : Finset ι) :
    tall A P (sweep D X U h (k+1) J) =
      tall (A*(P*U*1)) P (sweep D X U h k J) -
      h * ∑ e ∈ near D J, (tall (A*(P*U*X e)) P (sweep D X U h k J) -
        tall (A*(P*U*X e)) P (sweep D X U h k (J \ D e))) := by
  rw [sweep_next,← g.push (Commute.one_right _),mul_one]
  have he (e : E) (B : Mat α) := g.push (hw e) A B
  simp only [← he]
  simp only [tall,mul_sub,Matrix.mul_smul,Finset.mul_sum,
    trace_sub,trace_smul,trace_sum,Complex.sub_re,Complex.smul_re,Complex.re_sum,smul_eq_mul]

structure Sparse (D : E → Finset ι) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  few : ∀ e, (D e).card ≤ 2
  load : ∀ J, ((near D J).card:ℝ) ≤ c*J.card

structure Acts (X : E → Mat α) (P : Mat α) : Prop where
  unit : ∀ e, X e ∈ unitaryGroup α ℂ
  sym : ∀ e, Commute P (X e)

theorem discrete (g : Stage P U) (hx : Acts X P) (hd : Sparse D c) (hz : 1 ≤ z)
    (hn : 0 < n) (hh : 0 ≤ h) (ha : Chain P U m A) (hl : k + m = 4*n) (J : Finset ι) :
    |tall A P (sweep D X U h k J)| ≤ rate h c z k ^ J.card * bill P U n := by
  induction k generalizing J m A with
  | zero =>
    simp only [sweep,pow_zero,diff_const]
    split
    next he =>
      subst J
      have hm : m = 4*n := by omega
      subst m
      simpa only [card_empty,pow_zero,one_mul,tall,mul_one] using ha.absolute g hn
    next =>
      simp [tall]
      exact mul_nonneg (pow_nonneg (rate_pos hz).le _) (g.nonneg hn)
  | succ k ih =>
    have he : k+(m+1) = 4*n := by omega
    rw [g.recur hx.sym A]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hh]
    refine le_trans ?_ (rate_step (k := k) hz hd.nonneg hh (g.nonneg hn) (hd.load J))
    refine add_le_add (ih (ha.extend (one_mem _)) he J)
      (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hh)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun e _ => (abs_sub _ _).trans
      (add_le_add (ih (ha.extend (hx.unit e)) he J)
        ((ih (ha.extend (hx.unit e)) he (J \ D e)).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rate_up hz hd.nonneg hh (hd.few e)) (g.nonneg hn)

end Dyson.Core.Window
