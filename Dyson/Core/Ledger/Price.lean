module
public import Dyson.Core.Process.Invariant

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}

def wgt (W : Bits ι → ℝ) (p : ℝ) (x : Bits ι) :=
  Switches.prior (fun _ => p) x * W x

def E (W : Bits ι → ℝ) (p : ℝ) (f : Bits ι → ℝ) :=
  (∑ x, wgt W p x * f x) / ∑ x, wgt W p x

structure Safe (W : Bits ι → ℝ) (p : ℝ) : Prop where
  rate : p ∈ Set.Icc (0:ℝ) 1
  pos : ∀ x, 0 < W x
  ratio : ∀ i x, W (toggle i x) ≤ 4 * W x

def one (A : Prop) : ℝ := if A then 1 else 0
theorem one_nn (A : Prop) : 0 ≤ one A := by unfold one; split <;> norm_num
theorem one_le (A : Prop) : one A ≤ 1 := by unfold one; split <;> norm_num
theorem union_one {A : Prop} {D : Finset Y} {P : Y → Prop}
    (ha : A → ∃ i ∈ D, P i) : one A ≤ ∑ i ∈ D, one (P i) := by
  by_cases h : A
  · obtain ⟨i,hi,hp⟩ := ha h
    exact le_trans (by simp [one,h,hp] : one A ≤ one (P i))
      (single_le_sum (fun _ _ => one_nn _) hi)
  simp [one,h]

theorem Safe.weight (hw : Safe W p) (x : Bits ι) : 0 ≤ wgt W p x :=
  mul_nonneg (prior_nn (fun _ => hw.rate) x) (hw.pos x).le

theorem Safe.total (hw : Safe W p) : 0 < ∑ x, wgt W p x := by
  by_contra! h
  have hz := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun x _ => hw.weight x)).mp
    (h.antisymm (sum_nonneg fun x _ => hw.weight x))
  have ht : ∑ x : Bits ι, Switches.prior (fun _ => p) x = 0 := by
    exact sum_eq_zero fun x hx => (mul_eq_zero.mp (hz x hx)).resolve_right (hw.pos x).ne'
  rw [Switches.prior_sum] at ht
  exact one_ne_zero ht

theorem Safe.mono (hw : Safe W p) (hf : ∀ x, f x ≤ g x) : E W p f ≤ E W p g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hf x) (hw.weight x)) hw.total.le

theorem Safe.const (hw : Safe W p) (c : ℝ) : E W p (fun _ => c) = c := by
  rw [E,← Finset.sum_mul,mul_div_cancel_left₀ _ hw.total.ne']

theorem E_scale (W : Bits ι → ℝ) (p c : ℝ) (f : Bits ι → ℝ) :
    E W p (fun x => c*f x) = c*E W p f := by
  simp only [E,← mul_div_assoc,Finset.mul_sum,mul_left_comm c]

theorem E_sum (W : Bits ι → ℝ) (p : ℝ) (D : Finset Y) (F : Y → Bits ι → ℝ) :
    E W p (fun x => ∑ i ∈ D, F i x) = ∑ i ∈ D, E W p (F i) := by
  simp only [E,Finset.mul_sum,← Finset.sum_div];rw [sum_comm]

theorem E_add (W : Bits ι → ℝ) (p : ℝ) (f g : Bits ι → ℝ) :
    E W p (fun x => f x + g x) = E W p f + E W p g := by
  simp [E,mul_add,sum_add_distrib,add_div]

theorem E_eq (W : Bits ι → ℝ) (p : ℝ) (f : Bits ι → ℝ) :
    E W p f = avg (fun _ => p) (fun x => W x*f x)/avg (fun _ => p) W := by
  simp [E,wgt,avg,mul_assoc]

theorem Safe.hit (hw : Safe W p) (i : ι) (hf : ∀ x, 0 ≤ f x)
    (hc : ∀ x, f (sub i true x) = f (sub i false x)) :
    E W p (fun x => one (x i) * f x) ≤ 4*p*E W p f := by
  rw [E_eq,E_eq,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.total.le
  rw [cases_avg _ i,cases_avg _ i (fun x => W x * f x)]
  simp only [Switches.sub_self,Bool.false_eq_true,one,ite_true,ite_false,zero_mul,mul_zero,one_mul,
    avg_const,zero_add,hc]
  rw [← avg_scale,← avg_scale,← avg_add,← avg_scale]
  apply avg_mono (fun _ => hw.rate)
  intro x
  have ht := hw.ratio i (sub i false x)
  simp only [toggle,Switches.sub_self,Bool.not_false] at ht
  rw [show sub i true (sub i false x) = sub i true x by simp [Switches.sub]] at ht
  have hp := hw.rate
  have h1 := mul_le_mul_of_nonneg_right ht (hf (sub i false x))
  nlinarith [mul_nonneg hp.1 (mul_nonneg (hw.pos (sub i true x)).le (hf (sub i false x))),
    mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sub_nonneg.mpr h1),
    mul_nonneg (sq_nonneg p) (mul_nonneg (hw.pos (sub i true x)).le (hf (sub i false x)))]

theorem Safe.single (hw : Safe W p) (i : ι) : E W p (fun x => one (x i)) ≤ 4*p := by
  simpa [hw.const] using hw.hit i (f:=fun _ => 1) (by simp) (by simp)

theorem Safe.pair (hw : Safe W p) (hne : i ≠ j₀) :
    E W p (fun x => one (x i ∧ x j₀)) ≤ (4*p)^2 := by
  have he : (fun x : Bits ι => one (x i ∧ x j₀)) =
      (fun x => one (x i) * one (x j₀)) := by
    funext x
    cases hx : x i <;> simp [one]
  rw [he,sq]
  exact (hw.hit i (f:=fun x => one (x j₀)) (fun _ => one_nn _) (fun x => by
    rw [sub_other hne.symm,sub_other hne.symm])).trans
      (mul_le_mul_of_nonneg_left (hw.single _) (mul_nonneg (by norm_num) hw.rate.1))

end Dyson.Core.Ledger
