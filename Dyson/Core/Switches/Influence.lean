module
public import Dyson.Core.Switches.Ratio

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

def factor (R : ℝ) := Real.exp (16388*R) * 16384 * 49152
def influence (p z K R : ℝ) := 16*(8*K+factor R*p*K*(8/(1-z)))

structure Scope (F : Y → Bits ι → ℝ) (T : Y → Finset ι) (p K R : ℝ) : Prop where
  mass : ∀ y, p*(T y).card ≤ R
  overlap : ∀ j, (∑ y, if j ∈ T y then (1:ℝ) else 0) ≤ K
  range : ∀ y x, |F y x| ≤ 1
  uses : ∀ y, Uses (T y) (F y)
  degree : 0 ≤ K
  time : 0 ≤ R

theorem factor_pos (R : ℝ) : 0 < factor R := by unfold factor;positivity

theorem price_bound (hp : 0 ≤ p) (h : p*D.card ≤ R) : price p 4096 D ≤ Real.exp (16388*R) := by
  unfold price
  apply (pow_le_pow_left₀ (by positivity) (show 1 + (4+(4:ℝ)*4096)*p ≤ Real.exp (16388*p) by
    linarith [Real.add_one_le_exp (16388*p)]) D.card).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith

theorem Scope.sum_le (h : Scope F T p K R) (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j) :
    (∑ y, ∑ j ∈ T y, c j) ≤ K * ∑ j, c j := by
  have he y : ∑ j ∈ T y, c j = ∑ j, (if j ∈ T y then (1:ℝ) else 0)*c j := by
    simp [ite_mul,← Finset.sum_filter]
  simp_rw [he]
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun j _ => by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right (h.overlap j) (hc j)

theorem single (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hq : Limited p q)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (h : Scope F T p K R) (i : ι) (y : Y) :
    let N := norm E (update q i 0) z
    |contrast E q z i (F y)| ≤
      (8*N^2)*(if i ∈ T y then 1 else 0) +
      factor R*p*N * (∑ j ∈ T y, cost E (update q i 0) z i j) := by
  intro N
  have hp' := hp.1
  have hu := hq.set i (a:=0) (Or.inl ⟨le_rfl,hp'⟩)
  have hv := hu.proper (hp.2.trans (by norm_num))
  have hn : 0 < N := norm_pos E hv hz.1
  have hm : 0 ≤ ∑ j ∈ T y, cost E (update q i 0) z i j :=
    sum_nonneg fun j _ => cost_nn E hv hz i j
  by_cases hi : i ∈ T y
  · rw [ite_eq_left hi,mul_one]
    apply (crude E (hq.proper (hp.2.trans (by norm_num))) hz (h.range y) i).trans
    have := factor_pos R
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hi,mul_zero,zero_add,distant E hi (h.uses y)]
  apply (local_effect E hp hu hz hi (h.uses y) (h.range y)).trans
  apply (mul_le_mul_of_nonneg_right (price_bound hp' (h.mass y)) (by unfold N at hn; positivity)).trans
  unfold N factor
  exact le_of_eq (by ring)

theorem variation_sum (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hq : Limited p q)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (h : Scope F T p K R)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    ∑ y, |mean E (update q i a) z (F y) - mean E (update q i b) z (F y)| ≤
      |a-b| * influence p z K R := by
  have hq' := hq.proper (hp.2.trans (by norm_num))
  let u := update q i 0
  let N := norm E u z
  have hu : Proper u := hq'.set i (by norm_num)
  have hn : 0 < N := norm_pos E hu hz.1
  have hc := h.sum_le _ (cost_nn E hu hz i)
  have hd := hc.trans (mul_le_mul_of_nonneg_left (cost_sum E hu hz i) h.degree)
  have ht := hp.1
  have hf := factor_pos R
  apply (sum_le_sum (s:=univ) (fun y _ => variation E hq' hz (F y) ha hb i)).trans
  rw [← Finset.sum_div,← Finset.mul_sum]
  have hs := sum_le_sum (s:=univ) (fun y _ => single E hp hq hz h i y)
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  have hy := hs.trans (add_le_add (mul_le_mul_of_nonneg_left (h.overlap i)
    (by positivity : 0 ≤ 8*N^2)) (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ factor R*p*N)))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy
    (by positivity : 0 ≤ |a-b| * 16)) (sq_nonneg N)).trans
  rw [div_le_iff₀ (pow_pos hn 2)]
  unfold influence N
  exact le_of_eq (by ring)

end Dyson.Core.Switches
