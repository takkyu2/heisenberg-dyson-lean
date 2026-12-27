module
public import Dyson.Core.Switches.Influence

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
variable {F : Y → Bits ι → ℝ} {T : Y → Finset ι}

def distance (q r : ι → ℝ) := ∑ i, |r i-q i|

theorem gain_nn (hp : 0 ≤ p) (hz : z < 1) (hk : 0 ≤ K) (R : ℝ) :
    0 ≤ influence p z K R := by unfold influence;have := factor_pos R;have := sub_pos.mpr hz;positivity

theorem compare_on (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hq : Limited p q)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (h : Scope F T p K R)
    (hr : Limited p r) (D : Finset ι) (he : ∀ i ∉ D, r i = q i) :
    ∑ y, |mean E r z (F y) - mean E q z (F y)| ≤
      (∑ i ∈ D, |r i-q i|) * influence p z K R := by
  have hp' := hp.2.trans (show (1:ℝ)/4 ≤ 1 by norm_num)
  induction D using Finset.induction_on generalizing r with
  | empty =>
    have : r = q := funext fun i => he i (notMem_empty i)
    simp [this]
  | @insert i D hi ih =>
    let v := update r i (q i)
    have hv : Limited p v := hr.set i (hq i)
    have hh := ih hv (fun j hj => by
      by_cases ht : j=i
      · rw [ht];exact update_self ..
      rw [show v j = r j from update_of_ne ht _ _,he j (by simp [ht,hj])])
    have h1 := variation_sum E hp hr hz h (hr.proper hp' i) (hq.proper hp' i) i
    rw [update_eq_self] at h1
    have hf : ∑ j ∈ D, |v j-q j| = ∑ j ∈ D, |r j-q j| :=
      sum_congr rfl fun j hj => by unfold v; rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [hf] at hh
    rw [sum_insert hi,add_mul]
    apply le_trans _ (add_le_add h1 hh)
    rw [← sum_add_distrib]
    exact sum_le_sum fun y _ => abs_sub_le _ (mean E v z (F y)) _

theorem compare (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hq : Limited p q)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (h : Scope F T p K R)
    (hr : Limited p r) :
    ∑ y, |mean E r z (F y) - mean E q z (F y)| ≤
      distance q r * influence p z K R :=
  compare_on E hp hq hz h hr univ (fun i hi => False.elim (hi (mem_univ _)))

theorem uniform (hp : 0 ≤ p) (ι : Type) : Limited p (fun _ : ι => p) :=
  fun _ => Or.inl ⟨hp,le_rfl⟩

def code (x : Bool) : ℝ := if x then 1 else 0
def freeze (q : ι → ℝ) (D : Finset ι) (x : Bits ι) := fun i => if i ∈ D then code (x i) else q i
def marks (D : Finset ι) (x : Bits ι) := ∑ i ∈ D, code (x i)

theorem code_nn (v : Bool) : 0 ≤ code v := by cases v <;> simp [code]
theorem marks_nn (D : Finset ι) (x : Bits ι) : 0 ≤ marks D x := sum_nonneg fun _ _ => code_nn _

theorem proper_freeze (hq : Proper q) (D : Finset ι) (x : Bits ι) : Proper (freeze q D x) := by
  intro i;unfold freeze;split;cases x i <;> norm_num [code];exact hq i

theorem freeze_distance (hp : 0 ≤ p) (D : Finset ι) (x : Bits ι) :
    distance (fun _ => p) (freeze (fun _ => p) D x) ≤ marks D x + p*D.card := by
  unfold distance
  rw [← sum_subset (subset_univ D) (fun i _ hi => by simp [freeze,hi])]
  apply le_trans (b:=∑ i ∈ D, (code (x i)+p))
  · refine sum_le_sum fun i hi => ?_
    simp only [freeze,ite_eq_left hi]
    simpa only [abs_of_nonneg hp,abs_of_nonneg (code_nn (x i))] using abs_sub (code (x i)) p
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm p];exact le_rfl

theorem freeze_limited (hp : 0 ≤ p) (D : Finset ι) (x : Bits ι) :
    Limited p (freeze (fun _ => p) D x) := by
  intro i
  unfold freeze code
  split_ifs <;> simp [hp]

end Dyson.Core.Switches
