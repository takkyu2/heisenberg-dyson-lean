module
public import Dyson.Core.Switches.Effect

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

theorem Proper.set (hq : Proper q) (i : ι) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Proper (update q i a) := by
  intro j
  by_cases hj : j=i
  · rwa [hj,update_self]
  rw [update_of_ne hj];exact hq _

theorem Limited.set (hq : Limited p q) (i : ι) (ha : a ∈ Set.Icc (0:ℝ) p ∨ a = 1) :
    Limited p (update q i a) := by
  intro j
  by_cases hj : j=i
  · rwa [hj,update_self]
  rw [update_of_ne hj];exact hq _

theorem first (q : ι → ℝ) (i : ι) (f : Bits ι → ℝ) :
    avg (update q i 0) f = avg q (fun x => f (sub i false x)) := by simp [split_avg]

theorem last (q : ι → ℝ) (i : ι) (f : Bits ι → ℝ) :
    avg (update q i 1) f = avg q (fun x => f (sub i true x)) := by simp [split_avg]

theorem avg_on (q : ι → ℝ) (i : ι) (f : Bits ι → ℝ) (a : ℝ) :
    avg (update q i a) f = (1-a)*avg (update q i 0) f + a*avg (update q i 1) f := by
  rw [first,last,split_avg]

theorem input_shift (q : ι → ℝ) (z : ℝ) (i : ι) :
    extra E (update q i 0) z i = norm E (update q i 1) z ∧
    extra E (update q i 1) z i = norm E (update q i 0) z := by
  simp only [extra,norm,first,last,toggle,sub,update_self,update_idem,Bool.not_false,Bool.not_true,and_self]

theorem extra_le (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (i : ι) :
    extra E q z i ≤ 4 * norm E q z := by
  rw [← extra_eq, ← batch_norm]
  apply (batch_upper (state_nonneg E hq) (fun _ => ⟨hz.1,hz.2.le⟩) (ports_swap E i)).trans
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ports_size E i)).trans (by norm_num))
    (batch_nonneg (state_nonneg _ hq) (fun _ => hz.1) _)

theorem scale (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (i : ι) :
    norm E (update q i 1) z ≤ 4*norm E (update q i 0) z ∧
    norm E (update q i 0) z ≤ 4*norm E (update q i 1) z := by
  obtain ⟨ha,hb⟩ := input_shift E q z i
  exact ⟨ha ▸ extra_le E (hq.set i (a:=0) (by norm_num)) hz i,
    hb ▸ extra_le E (hq.set i (a:=1) (by norm_num)) hz i⟩

theorem lower (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    norm E (update q i 0) z / 4 ≤ norm E (update q i a) z := by
  have hs := (scale E hq hz i).2
  have hc := norm_pos E (hq.set i (a:=0) (by norm_num)) hz.1
  rw [norm,norm,avg_on q i (Wt E z) a]
  unfold norm at hs hc
  linarith only [mul_le_mul_of_nonneg_left hs ha.1,mul_le_mul_of_nonneg_right ha.2 hc.le]

theorem mean_le (hq : Proper q) (hz : 0 < z) (hf : ∀ x, |f x| ≤ 1) :
    |together q (Wt E z) f| ≤ norm E q z := by
  unfold together avg norm
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (prior_nn hq _),abs_of_pos (Wt_pos E hz _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Wt_pos E hz _).le (hf x)) (prior_nn hq _)

def contrast (q : ι → ℝ) (z : ℝ) (i : ι) (f : Bits ι → ℝ) :=
  together (update q i 1) (Wt E z) f * norm E (update q i 0) z -
    together (update q i 0) (Wt E z) f * norm E (update q i 1) z

theorem variation (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (f : Bits ι → ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    |mean E (update q i a) z f - mean E (update q i b) z f| ≤
      |a-b| * 16*|contrast E q z i f|/(norm E (update q i 0) z)^2 := by
  have hx := norm_pos E (hq.set i ha) hz.1
  have hy := norm_pos E (hq.set i hb) hz.1
  have ht := norm_pos E (hq.set i (a:=0) (by norm_num)) hz.1
  have he : together (update q i a) (Wt E z) f * norm E (update q i b) z -
      together (update q i b) (Wt E z) f * norm E (update q i a) z = (a-b)*contrast E q z i f := by
    unfold contrast together norm
    rw [avg_on q i _ a,avg_on q i _ b,avg_on q i _ b,avg_on q i _ a];ring
  rw [mean,mean,div_sub_div _ _ hx.ne' hy.ne',mul_comm (norm E (update q i a) z) (together _ _ _),he,abs_div,abs_mul,abs_of_pos (mul_pos hx hy)]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (lower E hq hz ha i) (lower E hq hz hb i) (by positivity) hx.le)).trans
  exact le_of_eq (by ring)

theorem distant (hi : i ∉ D) (hf : Uses D f) (q : ι → ℝ) (z : ℝ) :
    contrast E q z i f = together (update q i 0) (effect E (update q i 0) z i) f := by
  have he (x : Bits ι) : f (sub i false x) = f (sub i true x) := by
    apply hf
    intro j hj
    have h := ne_of_mem_of_not_mem hj hi
    rw [sub_other h,sub_other h]
  rw [contrast,together,together,together,first,last,first]
  simp only [effect,(input_shift E q z i).1,toggle,sub_self,Bool.not_false,
    show ∀ x : Bits ι, sub i true (sub i false x) = sub i true x by simp [sub],he]
  simp only [avg,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]

theorem crude (hq : Proper q) (hz : z ∈ Set.Ioo (0:ℝ) 1) (hf : ∀ x, |f x| ≤ 1) (i : ι) :
    |contrast E q z i f| ≤ 8*(norm E (update q i 0) z)^2 := by
  have h₀ := hq.set i (a:=0) (by norm_num)
  have h₁ := hq.set i (a:=1) (by norm_num)
  have h0 := norm_pos E h₀ hz.1
  have h1 := norm_pos E h₁ hz.1
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos h0,abs_of_pos h1]
  linarith only [mul_le_mul_of_nonneg_right (mean_le E h₁ hz.1 hf) h0.le,
    mul_le_mul_of_nonneg_right (mean_le E h₀ hz.1 hf) h1.le,
    mul_le_mul_of_nonneg_right (scale E hq hz i).1 h0.le]

end Dyson.Core.Switches
