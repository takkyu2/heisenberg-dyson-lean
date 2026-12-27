module
public import Dyson.Core.Layer.Rotor
public import Dyson.Core.Dilute.Product

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n : ℕ} [NeZero n]

open scoped Matrix.Norms.Operator

def off : Bits ι := fun _ => false
def lit (i : ι) := Switches.sub i true off
def rates (D : Finset ι) (p : ℝ) : ι → ℝ := fun i => if i ∈ D then p else 0

theorem inactive {x : Bits ι} {q : ι → ℝ} (hx : Switches.prior q x ≠ 0)
    {i : ι} (hi : q i = 0) : x i = false := by
  by_contra! hn
  exact hx (prod_eq_zero (mem_univ i) (by simp [bit,hi,hn]))

theorem blank (f : Bits ι → ℝ) : avg (fun _ => 0) f = f off := by
  rw [← avg_const (ι:=ι) (fun _ => 0) (f off)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Switches.prior (fun _ => 0) x = 0
  · rw [h,zero_mul,zero_mul]
  rw [show x = off from funext fun _ => inactive h rfl]

def integrate (F : Bits ι → M α) (q : ι → ℝ) : M α :=
  of fun i j => avg q (fun x => F x i j)

theorem integrate_zero (F : Bits ι → M α) (D : Finset ι) :
    integrate F (rates D 0) = F off := by
  rw [show rates D 0 = fun _ => 0 from funext fun _ => by simp [rates]]
  ext i j; simp [integrate,blank]

theorem integrate_step (F : Bits ι → M α) {i : ι} {D : Finset ι} (hi : i ∉ D) (p : ℝ) :
    integrate F (rates (insert i D) p) =
      (1-p) • integrate F (rates D p) + p • integrate (F ∘ Switches.sub i true) (rates D p) := by
  have he : rates (insert i D) p = update (rates D p) i p := by
    funext j
    by_cases hj : j = i
    · subst j;simp [rates]
    rw [update_of_ne hj];simp [rates,hj]
  ext a b
  simp only [integrate,of_apply,he,split_avg,Function.comp_apply]
  congr 2
  apply sum_congr rfl
  intro x _
  by_cases hx : Switches.prior (rates D p) x = 0
  · rw [hx,zero_mul,zero_mul]
  have hf := inactive hx (i:=i) (by simp [rates,hi])
  dsimp only [Switches.sub]
  rw [← hf,update_eq_self]

theorem integrate_deriv (F : Bits ι → M α) (D : Finset ι) :
    HasDerivAt (fun p => integrate F (rates D p)) (∑ i ∈ D, (F (lit i)-F off)) 0 := by
  induction D using Finset.induction_on generalizing F with
  | empty => simp only [show ∀ p : ℝ, rates (∅:Finset ι) p = fun _ => 0 from fun _ => funext fun _ => by simp [rates],sum_empty]
             exact hasDerivAt_const ..
  | @insert i D hi ih =>
    simp_rw [integrate_step F hi]
    have he := (((hasDerivAt_id' (0:ℝ)).const_sub 1).smul (ih F)).add
      ((hasDerivAt_id' (0:ℝ)).smul (ih (F ∘ Switches.sub i true)))
    simp only [Pi.add_def,integrate_zero,Function.comp_apply,sub_zero,
      one_smul,neg_smul,zero_smul] at he
    rw [sum_insert hi]
    convert! he using 1
    simp [lit]
    abel

theorem derivative (F : Bits ι → M α) :
    HasDerivAt (fun p => integrate F (fun _ => p)) (∑ i, (F (lit i)-F off)) 0 := by
  simpa [show ∀ p : ℝ, rates (univ:Finset ι) p = fun _ => p from fun _ => funext fun _ => by simp [rates]] using integrate_deriv F univ

end Dyson.Core.Layer
