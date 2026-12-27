module
public import Dyson.Core.Switches.Predict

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
variable {n : ℕ} {ε V : ℝ}

def moment (q : ι → ℝ) (z : ℝ) (F : Y → Bits ι → ℝ) (n : ℕ) :=
  mean E q z (fun x => sample F x ^ n)

theorem power (F : Y → Bits ι → ℝ) (n : ℕ) (x : Bits ι) :
    sample F x ^ n = ∑ t : Fin n → Y, product F t x := by
  rw [show sample F x ^ n = ∏ _ : Fin n, ∑ y, F y x by simp [sample]]
  exact Fintype.prod_sum (fun _ : Fin n => fun y => F y x)

theorem moment_step (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (h : Scope F T p K R) (hF : ∀ y x, F y x ∈ Set.Icc (exp (-1)) 1) (n : ℕ) :
    let q := fun _ : ι => p
    moment E q z F (n+1) ≤ (mean E q z (sample F)+n*risk p z K R) * moment E q z F n := by
  intro q
  simp only [moment,pow_succ,power F n,Finset.sum_mul]
  rw [mean_sum E q z univ (fun t x => product F t x*sample F x),mean_sum E q z univ
    (fun t x => product F t x),Finset.mul_sum]
  exact sum_le_sum fun t _ => revealed E hp hz h (product_cost hp.1 h t)
    (local_product h t) (product_range hF t)

theorem sample_range (hF : ∀ y x, F y x ∈ Set.Icc (exp (-1)) 1) (x : Bits ι) :
    sample F x ∈ Set.Icc (0:ℝ) (Fintype.card Y) := by
  refine ⟨sum_nonneg fun y _ => (exp_pos _).le.trans (hF y x).1,?_⟩
  unfold sample
  simpa using sum_le_sum (s:=univ) fun y _ => (hF y x).2

theorem mean_range (hq : Proper q) (hz : 0 < z) (hF : ∀ y x, F y x ∈ Set.Icc (exp (-1)) 1) :
    mean E q z (sample F) ∈ Set.Icc (0:ℝ) (Fintype.card Y) := by
  exact ⟨(mean_const E hq hz 0).ge.trans (mean_mono E hq hz fun x => (sample_range hF x).1),
    (mean_mono E hq hz fun x => (sample_range hF x).2).trans (mean_const E hq hz _).le⟩

theorem moments (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (h : Scope F T p K R) (hF : ∀ y x, F y x ∈ Set.Icc (exp (-1)) 1)
    {u : ℝ} (ht : n*risk p z K R ≤ u) :
    let q := fun _ : ι => p
    moment E q z F n ≤ (mean E q z (sample F)+u)^n := by
  intro q
  have hr := risk_nn hp.1 hz.2 h.degree h.time
  have hq : Proper q := normal hp.1 (hp.2.trans (by norm_num)) ι
  have hm := (mean_range E hq hz.1 hF).1
  have hu := (mul_nonneg (Nat.cast_nonneg n) hr).trans ht
  induction n with
  | zero => simp [moment,mean_const E hq hz.1]
  | succ n ih =>
    have he := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hr).trans ht
    rw [pow_succ']
    exact (moment_step E hp hz h hF n).trans
      ((mul_le_mul_of_nonneg_left (ih he) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) (by positivity)))

theorem scalar {M t : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hv : 0 < V) (hm : M ∈ Set.Icc (0:ℝ) V) (ht : 0 < t)
    (hn : n = ⌊ε*V/(2*t)⌋₊) :
    (M+ε*V/2)^n ≤ (M+ε*V)^n * (exp 1 * exp (-(ε^2*V/(8*t)))) := by
  have hε := he.1
  have hm' := hm.1
  have hh : M+ε*V/2 ≤ (M+ε*V)*exp (-(ε/4)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left hm.2 he.1.le, mul_le_mul_of_nonneg_right
      (show ε^2 ≤ ε by nlinarith [he.2]) hv.le]
  apply (pow_le_pow_left₀ (by positivity) hh n).trans
  rw [mul_pow,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have ha : ε*V/(2*t) < n+1 := by rw [hn];exact Nat.lt_floor_add_one _
  have hb := mul_lt_mul_of_pos_left ha hε
  rw [show ε*(ε*V/(2*t)) = 4*(ε^2*V/(8*t)) by ring] at hb
  linarith only [hb,he.2]

theorem tail (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (h : Scope F T p K R) (hF : ∀ y x, F y x ∈ Set.Icc (exp (-1)) 1)
    (he : ε ∈ Set.Ioc (0:ℝ) 1) (hv : 0 < (Fintype.card Y:ℝ))
    {t : ℝ} (ht : 0 < t) (hr : risk p z K R ≤ t) :
    let q := fun _ : ι => p
    mean E q z (fun x =>
      if mean E q z (sample F) + ε*Fintype.card Y ≤ sample F x then 1 else 0) ≤
        exp 1 * exp (-(ε^2*Fintype.card Y/(8*t))) := by
  intro q
  let V := (Fintype.card Y:ℝ)
  let M := mean E q z (sample F)
  let n := ⌊ε*V/(2*t)⌋₊
  have hε := he.1
  have hq : Proper q := normal hp.1 (hp.2.trans (by norm_num)) ι
  have hm := mean_range E hq hz.1 hF
  have hn : (n:ℝ)*risk p z K R ≤ ε*V/2 := by
    have h0 := Nat.floor_le (show 0 ≤ ε*V/(2*t) by unfold V;positivity)
    rw [le_div_iff₀ (by positivity)] at h0
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans (by unfold n;linarith)
  have hh := moments E hp hz h hF hn
  have hM := add_pos_of_nonneg_of_pos hm.1 (mul_pos hε hv)
  apply le_of_mul_le_mul_left _ (pow_pos hM n)
  rw [← mean_scale]
  apply le_trans _ (hh.trans (scalar he hv hm ht rfl))
  apply mean_mono E hq hz.1
  intro x
  split
  next hx => rw [mul_one];exact pow_le_pow_left₀ hM.le hx n
  rw [mul_zero]
  exact pow_nonneg (sample_range hF x).1 _

end Dyson.Core.Switches
