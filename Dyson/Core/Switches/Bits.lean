module
public import Dyson.Core.PortsMix.Paths

@[expose] public section
noncomputable section
namespace Dyson.Core.Switches
open Finset Matrix Function HalfPlane Network PortsMix Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {q r : ι → ℝ} {i j : ι} {A B D S : Finset ι} {p a b c z K R : ℝ}
variable {x y : ι → Bool} {f g W : (ι → Bool) → ℝ}

abbrev Bits (ι : Type) := ι → Bool
def bit (p : ℝ) (v : Bool) : ℝ := if v then p else 1-p
def prior (q : ι → ℝ) (x : Bits ι) := ∏ i, bit (q i) (x i)
def avg (q : ι → ℝ) (f : Bits ι → ℝ) := ∑ x, prior q x*f x
def Proper (q : ι → ℝ) := ∀ i, q i ∈ Set.Icc (0:ℝ) 1
def Limited (p : ℝ) (q : ι → ℝ) := ∀ i, q i ∈ Set.Icc (0:ℝ) p ∨ q i = 1
def Uses (D : Finset ι) (f : Bits ι → ℝ) := ∀ x y : Bits ι, (∀ i ∈ D, x i = y i) → f x = f y
def sub (i : ι) (v : Bool) (x : Bits ι) := update x i v
def toggle (i : ι) (x : Bits ι) := sub i (!x i) x

@[simp] theorem sub_self (i : ι) (v : Bool) (x : Bits ι) : sub i v x i = v := update_self ..
theorem sub_other (h : j ≠ i) (v : Bool) (x : Bits ι) : sub i v x j = x j := by unfold sub;rw [update_of_ne h]
@[simp] theorem toggle_self (i : ι) (x : Bits ι) : toggle i x i = !x i := sub_self ..
theorem toggle_other (h : j ≠ i) (x : Bits ι) : toggle i x j = x j := sub_other h _ _
@[simp] theorem toggle_twice (i : ι) (x : Bits ι) : toggle i (toggle i x) = x := by
  simp [toggle,sub]

theorem Limited.proper (h : Limited p q) (hp : p ≤ 1) : Proper q := by
  intro i
  rcases h i with hh|hh
  · exact ⟨hh.1,hh.2.trans hp⟩
  rw [hh];norm_num

theorem prior_nn (hq : Proper q) (x : Bits ι) : 0 ≤ prior q x := by
  apply prod_nonneg
  intro i _
  unfold bit;split;exact (hq _).1;exact sub_nonneg.mpr (hq _).2

theorem prior_sum (q : ι → ℝ) : ∑ x, prior q x = 1 := by
  unfold prior
  rw [← Fintype.prod_sum (fun i => bit (q i))]
  simp [bit]

theorem avg_const (q : ι → ℝ) (a : ℝ) : avg q (fun _ => a) = a := by
  rw [avg,← Finset.sum_mul,prior_sum,one_mul]

theorem avg_mono (hq : Proper q) (h : ∀ x, f x ≤ g x) : avg q f ≤ avg q g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prior_nn hq x)

theorem avg_scale (q : ι → ℝ) (c : ℝ) (f : Bits ι → ℝ) :
    avg q (fun x => c*f x) = c*avg q f := expect_scale _ _ _

theorem avg_add (q : ι → ℝ) (f g : Bits ι → ℝ) :
    avg q (fun x => f x+g x) = avg q f + avg q g := expect_add _ _ _

theorem avg_sum (q : ι → ℝ) (T : Finset Y) (F : Y → Bits ι → ℝ) :
    avg q (fun x => ∑ t ∈ T, F t x) = ∑ t ∈ T, avg q (F t) := by
  simp only [avg,Finset.mul_sum];rw [sum_comm]

theorem split_avg (q : ι → ℝ) (i : ι) (p : ℝ) (f : Bits ι → ℝ) :
    avg (update q i p) f = (1-p)*avg q (fun x => f (sub i false x)) +
      p*avg q (fun x => f (sub i true x)) := by
  rw [← avg_scale,← avg_scale,← avg_add]
  let e : Bits ι ≃ Bits ι := (show Involutive (toggle i) from toggle_twice i).toPerm
  have he (g : Bits ι → ℝ) :
      2*∑ x, g x = ∑ x, (g x + g (toggle i x)) := by
    rw [sum_add_distrib,show ∑ x, g (toggle i x) = ∑ x, g x from Equiv.sum_comp e g,two_mul]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  unfold avg prior
  rw [he,he]
  refine sum_congr rfl fun x _ => ?_
  let R := ∏ j ∈ univ.erase i, bit (q j) (x j)
  have ht (q' : ι → ℝ) (y : Bits ι) (hh : ∀ j, j ≠ i → q' j = q j ∧ y j = x j) :
      ∏ j, bit (q' j) (y j) = bit (q' i) (y i)*R := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    exact prod_congr rfl fun j hj => by rw [(hh j (mem_erase.mp hj).1).1,(hh j (mem_erase.mp hj).1).2]
  have hh : ∀ j, j ≠ i → update q i p j = q j ∧ toggle i x j = x j :=
    fun _ hj => ⟨update_of_ne hj _ _,toggle_other hj _⟩
  rw [ht _ _ (fun _ hj => ⟨update_of_ne hj _ _,rfl⟩),ht _ _ hh,
    ht q x (fun _ _ => ⟨rfl,rfl⟩),ht q _ (fun _ hj => ⟨rfl,toggle_other hj _⟩),update_self]
  have hs : update x i (x i) = x := update_eq_self i x
  cases hx : x i <;> rw [hx] at hs <;> simp [bit,toggle,sub,hx,hs] <;> ring

theorem cases_avg (q : ι → ℝ) (i : ι) (f : Bits ι → ℝ) :
    avg q f = (1-q i)*avg q (fun x => f (sub i false x)) +
      q i*avg q (fun x => f (sub i true x)) := by
  simpa only [update_eq_self] using split_avg q i (q i) f

end Dyson.Core.Switches
