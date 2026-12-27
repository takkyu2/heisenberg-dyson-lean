module
public import Dyson.Core.Ledger.Clash

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}
variable {δ : Type} [Fintype δ] [DecidableEq δ] [NeZero k]
variable {u : Sheet δ (k*m)} {Z : Sheet δ (k*m) → ℝ} {w : ι → δ}

def Blind (A : ι → Prop) (f : Bits ι → Y) :=
  ∀ i, A i → ∀ x, f (sub i true x) = f (sub i false x)

theorem Safe.twice (hw : Safe W p) (i j : ι) (hf : ∀ x, 0 ≤ f x)
    (hi : ∀ x, f (sub i true x) = f (sub i false x))
    (hj : ∀ x, f (sub j true x) = f (sub j false x)) :
    E W p (fun x => double i j x * f x) ≤ (4*p)^2 * E W p f := by
  by_cases h : i = j
  · simp only [double,h,ne_eq,not_true_eq_false,false_and,one,ite_false,zero_mul,hw.const]
    exact mul_nonneg (sq_nonneg _) ((hw.const 0).symm.le.trans (hw.mono hf))
  have he : (fun x => double i j x * f x) =
      (fun x => one (x i) * (one (x j) * f x)) := by
    funext x
    cases hx : x i <;> simp [double,one,h,hx]
  rw [he,sq,mul_assoc]
  apply (hw.hit i (fun x => mul_nonneg (one_nn _) (hf x)) (fun x => by
    rw [sub_other (Ne.symm h),sub_other (Ne.symm h),hi])).trans
  exact mul_le_mul_of_nonneg_left (hw.hit j hf hj) (mul_nonneg (by norm_num) hw.rate.1)

theorem Safe.predict (hw : Safe W p) {A : ι → Prop} {X : Bits ι → Y}
    (hx : Blind A X) (I J : Y → ι) (hi : ∀ y, A (I y)) (hj : ∀ y, A (J y)) :
    E W p (fun x => double (I (X x)) (J (X x)) x) ≤ (4*p)^2 := by
  let F := fun y x => one (X x = y)
  have ht : (fun x => double (I (X x)) (J (X x)) x) =
      fun x => ∑ y, double (I y) (J y) x * F y x := by
    funext x;simp [F,one]
  rw [ht,E_sum]
  apply (sum_le_sum (s:=univ) fun y _ =>
    hw.twice (I y) (J y) (f:=F y) (fun x => one_nn _)
      (fun x => by unfold F;rw [hx _ (hi y)]) (fun x => by unfold F;rw [hx _ (hj y)])).trans
  rw [← Finset.mul_sum,← E_sum]
  simp [F,one,hw.const]

theorem fit_at (w : ι → δ) (b : Fin k) (i : Fin m × ι) :
    (fit w b i).1.divNat = b := by
  exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (b,i.1))

def Jam (w : ι → δ) (b : Fin k) (u : Sheet δ (k*m)) : Prop :=
  ∃ i j : Fin m × ι, fit w b i ≠ fit w b j ∧ u (fit w b i) ∧ u (fit w b j)

theorem Safe.bin_pair (hw : Safe Z p) (b : Fin k) {X : Sheet δ (k*m) → Y}
    (hx : Blind (fun i => i.1.divNat = b) X) (w : Y → ι → δ) :
    E Z p (fun u => one (Jam (m:=m) (w (X u)) b u)) ≤
      (m*Fintype.card ι:ℝ)^2 * (4*p)^2 := by
  let D := (Fin m × ι) × (Fin m × ι)
  let I := fun (a : D) (y : Y) => fit (w y) b a.1
  let J := fun (a : D) (y : Y) => fit (w y) b a.2
  let F := fun (a : D) (x : Sheet δ (k*m)) => double (I a (X x)) (J a (X x)) x
  apply le_trans (b:=E Z p (fun x => ∑ a, F a x))
  · refine hw.mono fun u => union_one ?_
    rintro ⟨i,j,h⟩
    exact ⟨(i,j),mem_univ _,h⟩
  rw [E_sum]
  apply (sum_le_sum (s:=univ) (fun (a : D) _ =>
    hw.predict hx (I a) (J a) (fun _ => fit_at _ _ _) (fun _ => fit_at _ _ _))).trans
  simp [D,sq]

end Dyson.Core.Ledger
