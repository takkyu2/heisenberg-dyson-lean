module
public import Dyson.Core.Switches.Moments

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
variable {ε V h s : ℝ}

def offset (F : Y → Bits ι → ℝ) (y : Y) (x : Bits ι) := 3/4+(1/4)*F y x

theorem Scope.shift (H : Scope F T p K R) :
    Scope (offset F) T p K R ∧ ∀ y x, offset F y x ∈ Set.Icc (exp (-1)) 1 := by
  have ha : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos 1)]
    linarith [add_one_le_exp 1]
  have hb y x : offset F y x ∈ Set.Icc (exp (-1)) 1 := by
    obtain ⟨hu,hv⟩ := abs_le.mp (H.range y x)
    unfold offset
    constructor <;> linarith
  refine ⟨⟨H.mass,H.overlap,fun y x => ?_,?_,H.degree,H.time⟩,hb⟩
  · rw [abs_of_pos ((exp_pos _).trans_le (hb y x).1)]
    exact (hb y x).2
  intro y u v he
  unfold offset; rw [H.uses y u v he]

theorem one_tail (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (H : Scope F T p K R) (he : ε ∈ Set.Ioc (0:ℝ) 1) (hv : 0 < (Fintype.card Y:ℝ))
    {t : ℝ} (ht : 0 < t) (hr : risk p z K R ≤ t) :
    let q := fun _ : ι => p
    mean E q z (fun x =>
      if ε*Fintype.card Y ≤ sample F x - mean E q z (sample F) then 1 else 0) ≤
        exp 1 * exp (-(ε^2*Fintype.card Y/(128*t))) := by
  intro q
  have hq : Proper q := normal hp.1 (hp.2.trans (by norm_num)) ι
  have he' : ε/4 ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have hh := tail E hp hz H.shift.1 H.shift.2 he' hv ht hr
  rw [show (ε/4)^2*Fintype.card Y/(8*t)=ε^2*Fintype.card Y/(128*t) by ring] at hh
  apply le_trans _ hh
  apply mean_mono E hq hz.1
  intro x
  have heq : sample (offset F) = fun x => (Fintype.card Y:ℝ)*(3/4) + 1/4*sample F x := by
    funext x
    simp only [offset,sample,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Finset.mul_sum]
  rw [heq,mean_add,mean_scale E _ z (1/4) (sample F),mean_const E hq hz.1]
  split_ifs <;> first | norm_num | linarith
  all_goals unfold q at *;linarith

def coefficient (s K R : ℝ) :=
  1+(1+(bill+1)*R)*16*(8*K+factor R*K*(8*s))

theorem fee_bound (hp : 0 ≤ p) (hz : z < 1) (hk : 0 ≤ K) (hr : 0 ≤ R) (hs : 0 ≤ s)
    (hh : h ∈ Set.Ioc (0:ℝ) 1) (hv : p*h ≤ s*(1-z)) :
    risk p z K R ≤ coefficient s K R/h := by
  have hb : 0 ≤ bill := by unfold bill;positivity
  have hf := factor_pos R
  rw [le_div_iff₀ hh.1]
  have he : p*h/(1-z) ≤ s := (div_le_iff₀ (by linarith)).mpr hv
  unfold risk influence coefficient
  have h1 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 8*K))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ factor R*K*8)))
    (by positivity : 0 ≤ (1+(bill+1)*R)*16)
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith only [h1]

theorem C1 (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (H : Scope F T p K R) (he : ε ∈ Set.Ioc (0:ℝ) 1) (hv : 0 < (Fintype.card Y:ℝ))
    (hh : h ∈ Set.Ioc (0:ℝ) 1) (hs : 0 ≤ s) (ht : p*h ≤ s*(1-z)) :
    let q := fun _ : ι => p
    mean E q z (fun x =>
      if ε*Fintype.card Y ≤ |sample F x - mean E q z (sample F)| then 1 else 0) ≤
        2*exp 1 * exp (-(ε^2/(128*coefficient s K R)*h*Fintype.card Y)) := by
  intro q
  have hq : Proper q := normal hp.1 (hp.2.trans (by norm_num)) ι
  have hc : 0 < coefficient s K R/h := by
    have := H.time;have := H.degree;have := hh.1
    unfold coefficient bill;have := factor_pos R;positivity
  have hr := fee_bound hp.1 hz.2 H.degree H.time hs hh ht
  let G := fun y x => (-1:ℝ)*F y x
  have hg : Scope G T p K R := by
    refine ⟨H.mass,H.overlap,fun y x => by simpa [G] using H.range y x,?_,H.degree,H.time⟩
    intro y u v he;unfold G;rw [H.uses y u v he]
  have h1 := one_tail E hp hz H he hv hc hr
  have h2 := one_tail E hp hz hg he hv hc hr
  rw [show ε^2/(128*coefficient s K R)*h*Fintype.card Y =
      ε^2*Fintype.card Y/(128*(coefficient s K R/h)) by
        rw [← mul_div_assoc,div_div_eq_mul_div];ring,two_mul,add_mul]
  apply le_trans _ (add_le_add h1 h2)
  rw [← mean_add]
  have hu : sample G = fun x => -1 * sample F x := by funext x; simp [sample,G]
  apply mean_mono E hq hz.1
  intro x
  rw [hu,mean_scale]
  unfold q
  simp only [le_abs,neg_mul,one_mul]
  split_ifs <;> norm_num <;> grind

end Dyson.Core.Switches
