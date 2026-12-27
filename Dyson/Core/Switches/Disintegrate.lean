module
public import Dyson.Core.Switches.Move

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

theorem freeze_more (q : ι → ℝ) (D : Finset ι) (hi : i ∉ D) (v : Bool) (x : Bits ι) :
    freeze q (insert i D) (sub i v x) = freeze (update q i (code v)) D x := by
  funext j;by_cases hj : j=i
  · simp [hj,freeze,hi]
  simp [hj,freeze,sub_other]

theorem tower (D : Finset ι) (q : ι → ℝ) (f : Bits ι → ℝ) :
    avg q (fun x => avg (freeze q D x) f) = avg q f := by
  induction D using Finset.induction_on generalizing q with
  | empty => simp [show ∀ x, freeze q ∅ x = q by intro x;funext i;simp [freeze],avg_const]
  | @insert i D hi ih =>
    have he (v : Bool) :
        avg q (fun x => avg (freeze q (insert i D) (sub i v x)) f) =
          avg (update q i (code v)) f := by
      have hr := ih (update q i (code v))
      rw [split_avg q i (code v) (fun x => avg (freeze (update q i (code v)) D x) f)] at hr
      have hh (x) (b) : freeze (update q i (code v)) D (sub i b x) =
          freeze (update q i (code v)) D x := by
        funext j;by_cases hj : j=i <;> simp [freeze,hj,hi,sub_other]
      simp only [hh] at hr
      simp only [freeze_more q D hi]
      linarith
    rw [cases_avg q i (fun x => avg (freeze q (insert i D) x) f),he,he]
    simp only [code,Bool.false_eq_true,ite_false,ite_true]
    rw [← avg_on,update_eq_self]

theorem supported (q : ι → ℝ) (D : Finset ι) (x y : Bits ι)
    (h : prior (freeze q D x) y ≠ 0) (i : ι) (hi : i ∈ D) : y i = x i := by
  by_contra he
  apply h
  apply prod_eq_zero (mem_univ i)
  cases hy : y i <;> cases hx : x i <;> simp_all [freeze,bit,code]

theorem restrict_mul (q : ι → ℝ) (D : Finset ι) (x : Bits ι)
    (hf : Uses D f) (g : Bits ι → ℝ) :
    avg (freeze q D x) (fun y => f y*g y) = f x * avg (freeze q D x) g := by
  rw [← avg_scale]
  exact sum_congr rfl fun y _ => by
    by_cases h : prior (freeze q D x) y = 0
    · simp [h]
    dsimp only
    rw [hf y x (supported q D x y h)]

theorem condition (hq : Proper q) (hz : 0 < z) (hf : Uses D f) (g : Bits ι → ℝ) :
    mean E q z (fun x => f x*g x) =
    mean E q z (fun x => f x*mean E (freeze q D x) z g) := by
  have ha : Uses D (fun x => f x*mean E (freeze q D x) z g) := by
    intro x y h
    have hh : freeze q D x = freeze q D y := by
      funext i;unfold freeze;split;next hi => rw [h i hi]
      rfl
    dsimp only
    rw [hh,hf x y h]
  rw [mean,mean,together,together]
  congr 1
  rw [← tower D q,← tower D q (fun x => f x * mean E (freeze q D x) z g * Wt E z x)]
  apply congrArg (avg q)
  funext x
  rw [restrict_mul q D x ha,show (fun t => f t*g t*Wt E z t) =
      (fun t => f t*(g t*Wt E z t)) by funext t;ring,restrict_mul q D x hf]
  try dsimp only
  rw [mean,together,mul_assoc]
  congr 1
  exact (div_mul_cancel₀ _ (norm_pos E (proper_freeze hq D x) hz).ne').symm

theorem mean_const (hq : Proper q) (hz : 0 < z) (c : ℝ) :
    mean E q z (fun _ => c) = c := by
  rw [mean,together,avg_scale]
  exact mul_div_cancel_right₀ _ (norm_pos E hq hz).ne'

theorem mean_mono (hq : Proper q) (hz : 0 < z) (h : ∀ x, f x ≤ g x) :
    mean E q z f ≤ mean E q z g :=
  div_le_div_of_nonneg_right (avg_mono hq fun x => mul_le_mul_of_nonneg_right (h x)
    (Wt_pos E hz x).le) (norm_pos E hq hz).le

theorem mean_add (q : ι → ℝ) (z : ℝ) (f g : Bits ι → ℝ) :
    mean E q z (fun x => f x+g x) = mean E q z f + mean E q z g := by
  simp only [mean,together,add_mul,avg_add,add_div]

theorem mean_scale (q : ι → ℝ) (z a : ℝ) (f : Bits ι → ℝ) :
    mean E q z (fun x => a*f x) = a*mean E q z f := by
  simp only [mean,together,mul_assoc,avg_scale,mul_div_assoc]

theorem mean_sum (q : ι → ℝ) (z : ℝ) (T : Finset Y) (F : Y → Bits ι → ℝ) :
    mean E q z (fun x => ∑ y ∈ T, F y x) = ∑ y ∈ T, mean E q z (F y) := by
  simp only [mean,together,Finset.sum_mul,Finset.mul_sum,avg,Finset.sum_div]
  exact sum_comm

end Dyson.Core.Switches
