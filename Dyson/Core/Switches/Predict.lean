module
public import Dyson.Core.Switches.Marks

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

open Real
variable {n : ℕ}

def sample (F : Y → Bits ι → ℝ) (x : Bits ι) := ∑ y, F y x
def risk (p z K R : ℝ) := (1+(bill+1)*R) * influence p z K R

theorem risk_nn (hp : 0 ≤ p) (hz : z < 1) (hk : 0 ≤ K) (hr : 0 ≤ R) :
    0 ≤ risk p z K R := by
  have := gain_nn hp hz hk R
  unfold risk bill
  positivity

theorem prediction (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (h : Scope F T p K R) (D : Finset ι) (x : Bits ι) :
    let q := fun _ : ι => p
    mean E (freeze q D x) z (sample F) ≤ mean E q z (sample F) +
      (marks D x + p*D.card) * influence p z K R := by
  intro q
  have he := compare E hp (uniform hp.1 ι) hz h (freeze_limited hp.1 D x)
  unfold sample
  rw [mean_sum,mean_sum,← sub_le_iff_le_add',← sum_sub_distrib]
  exact (sum_le_sum fun _ _ => le_abs_self _).trans (he.trans
    (mul_le_mul_of_nonneg_right (freeze_distance hp.1 _ _) (gain_nn hp.1 hz.2 h.degree _)))

theorem revealed (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (h : Scope F T p K R) (hd : p*D.card ≤ n*R) (hD : Uses D f)
    (hf : ∀ x, f x ∈ Set.Icc (exp (-(n:ℝ))) 1) :
    let q := fun _ : ι => p
    mean E q z (fun x => f x*sample F x) ≤
      (mean E q z (sample F) + n*risk p z K R) * mean E q z f := by
  intro q
  let A := mean E q z (sample F)
  let C := influence p z K R
  have hc : 0 ≤ C := gain_nn hp.1 hz.2 h.degree _
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hq : Proper q := normal hp'.1 hp'.2 _
  have hf' (x) : 0 ≤ f x := (exp_pos _).le.trans (hf x).1
  have h₀ : 0 ≤ mean E q z f :=
    (mean_const E hq hz.1 0).ge.trans (mean_mono E hq hz.1 hf')
  rw [condition E hq hz.1 hD]
  apply le_trans (b:=mean E q z (fun x => (A + p*D.card*C)*f x + C*(f x * marks D x)))
  · apply mean_mono E hq hz.1
    intro x
    exact (mul_le_mul_of_nonneg_left (prediction E hp hz h D x) (hf' x)).trans
      (le_of_eq (by unfold A C q;ring))
  rw [mean_add,mean_scale,mean_scale]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted E hp' hz D hf) hc)).trans
  unfold risk
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ bill+1 by unfold bill;positivity)) (mul_nonneg hc h₀)
  change (A+_)*mean E q z f + C*(_*mean E q z f) ≤ (A+_*(_*C))*mean E q z f
  linarith only [hh]

def product (F : Y → Bits ι → ℝ) (t : Fin n → Y) (x : Bits ι) := ∏ i, F (t i) x

theorem local_product (h : Scope F T p K R) (t : Fin n → Y) :
    Uses (univ.biUnion (fun i => T (t i))) (product F t) := by
  intro x y he
  refine prod_congr rfl fun i _ => h.uses (t i) x y fun j hj => he j ?_
  exact mem_biUnion.mpr ⟨i,mem_univ _,hj⟩

theorem product_cost (hp : 0 ≤ p) (h : Scope F T p K R) (t : Fin n → Y) :
    p*((univ.biUnion (fun i => T (t i))).card:ℝ) ≤ n*R := by
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
    (card_biUnion_le (s:=univ) (t:=fun i => T (t i)))) hp
  apply he.trans
  rw [Nat.cast_sum,Finset.mul_sum]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => h.mass (t i))

theorem product_range (h : ∀ y x, F y x ∈ Set.Icc (exp (-1)) 1) (t : Fin n → Y)
    (x : Bits ι) : product F t x ∈ Set.Icc (exp (-(n:ℝ))) 1 := by
  constructor
  · have ha := prod_le_prod₀ (s:=univ) (fun _ _ => (exp_pos (-1)).le)
      (fun i _ => (h (t i) x).1)
    rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,mul_neg_one] at ha
    exact ha
  have ha := prod_le_prod₀ (s:=univ) (fun i _ => (exp_pos _).le.trans (h (t i) x).1)
    (fun i _ => (h (t i) x).2)
  simpa only [prod_const_one] using! ha

end Dyson.Core.Switches
