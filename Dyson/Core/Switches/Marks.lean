module
public import Dyson.Core.Switches.Disintegrate

@[expose] public section
noncomputable section
namespace Dyson.Core.Switches
open Finset Matrix Function HalfPlane Network PortsMix Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {q r : ι → ℝ} {i j : ι} {A B D S : Finset ι} {p a b c z K R : ℝ}
variable {x y : ι → Bool} {f g W : (ι → Bool) → ℝ}
variable (E : Panel α ι)

open Real

def bill := 16 * exp 1

theorem normal (hp : 0 ≤ p) (hp' : p ≤ 1) (ι : Type) : Proper (fun _ : ι => p) :=
  fun _ => ⟨hp,hp'⟩

theorem exp_code (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (i : ι) :
    mean E q z (fun x => exp (code (x i))) ≤ exp (bill*q i) := by
  let a := norm E (update q i 0) z
  let b := norm E (update q i 1) z
  have hn : norm E q z = (1-q i)*a+q i*b := by
    simpa only [update_eq_self,a,b,norm] using avg_on q i (Wt E z) (q i)
  have hu : together q (Wt E z) (fun x => exp (code (x i))) = (1-q i)*a + q i*(exp 1*b) := by
    unfold a b together norm
    rw [cases_avg q i,first,last]
    simp only [sub_self,code,Bool.false_eq_true,ite_false,ite_true,exp_zero,one_mul,avg_scale]
  have h0 := norm_pos E hq hz.1
  have hb : 0 < b := norm_pos E (hq.set i (a:=1) (by norm_num)) hz.1
  have h1 : b ≤ 16*norm E q z := by
    have he := lower E hq hz (hq i) i
    rw [update_eq_self] at he
    unfold b
    linarith only [(scale E hq hz i).1,he]
  rw [mean,hu,div_le_iff₀ h0]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) h0.le)
  unfold bill
  linarith only [hn,mul_nonneg (hq i).1 hb.le,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (hq i).1 (exp_pos 1).le)]

theorem mean_rmul (q : ι → ℝ) (z a : ℝ) (f : Bits ι → ℝ) :
    mean E q z (fun x => f x*a) = mean E q z f*a := by
  simp only [mul_comm _ a,mean_scale]

theorem uses_exp (D : Finset ι) : Uses D (fun x => exp (marks D x)) := by
  intro x y he
  exact congrArg exp (sum_congr rfl fun i hi => congrArg code (he i hi))

theorem mgf (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1) (D : Finset ι) :
    mean E (fun _ => p) z (fun x => exp (marks D x)) ≤ exp (bill*p*D.card) := by
  have hq := normal hp.1 hp.2 ι
  induction D using Finset.induction_on with
  | empty => simp [marks,mean_const E hq hz.1]
  | @insert i D hi ih =>
    have he : (fun x => exp (marks (insert i D) x)) =
      fun x => exp (marks D x) * exp (code (x i)) := by
      funext x;rw [marks,sum_insert hi,exp_add,mul_comm];rfl
    rw [he,condition E hq hz.1 (uses_exp D) (fun x => exp (code (x i))),
        card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
    rw [← mean_rmul]
    apply mean_mono E hq hz.1
    intro x
    have hh := exp_code E (proper_freeze hq D x) hz i
    rw [show freeze (fun _ => p) D x i = p by simp [freeze,hi]] at hh
    exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem weighted (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (D : Finset ι) {n : ℕ} (hf : ∀ x, f x ∈ Set.Icc (exp (-(n:ℝ))) 1) :
    mean E (fun _ => p) z (fun x => f x * marks D x) ≤
      ((n:ℝ) + bill*p*D.card) * mean E (fun _ => p) z f := by
  let t := (n:ℝ) + bill*p*D.card
  have hq := normal hp.1 hp.2 ι
  have hh (x) : f x * marks D x ≤ (t-1)*f x + exp (-t)*exp (marks D x) := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (marks D x-t))
      ((exp_pos _).le.trans (hf x).1)
    have ha := he.trans (mul_le_of_le_one_left (exp_pos _).le (hf x).2)
    rw [sub_eq_neg_add,exp_add] at ha
    linarith only [ha]
  have h₁ := mean_mono E hq hz.1 hh
  rw [mean_add,mean_scale,mean_scale] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mgf E hp hz D) (exp_pos (-t)).le
  rw [← exp_add,show -t+bill*p*D.card = -(n:ℝ) by unfold t;ring] at h₂
  have h₃ := (mean_const E hq hz.1 (exp (-(n:ℝ)))).ge.trans (mean_mono E hq hz.1 (fun x => (hf x).1))
  change _ ≤ t * _
  linarith only [h₁,h₂,h₃]

end Dyson.Core.Switches
