module
public import Dyson.Core.Switches.Bits

@[expose] public section
noncomputable section
namespace Dyson.Core.Switches
open Finset Matrix Function HalfPlane Network PortsMix Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {q r : ι → ℝ} {i j : ι} {A B D S : Finset ι} {p a b c z K R : ℝ}
variable {x y : ι → Bool} {f g W : (ι → Bool) → ℝ}

def reverseAt (D : Finset ι) (x : Bits ι) : Bits ι :=
  fun i => if i ∈ D then !x i else x i

@[simp] theorem reverse_empty (x : Bits ι) : reverseAt ∅ x = x := by ext;simp [reverseAt]
theorem reverse_more (hi : i ∉ D) (x : Bits ι) :
    toggle i (reverseAt D x) = reverseAt (insert i D) x := by
  funext j
  by_cases he : j = i
  · subst j;simp [reverseAt,hi]
  simp [toggle_other he,reverseAt,he]

def fix (f : Bits ι → ℝ) (i : ι) (v : Bool) := fun x => f (sub i v x)
def together (q : ι → ℝ) (W f : Bits ι → ℝ) := avg q fun x => f x*W x

theorem Uses.fix (hf : Uses (insert i D) f) (v : Bool) : Uses D (fix f i v) := by
  intro x y hxy
  apply hf
  intro j hj
  by_cases he : j = i
  · rw [he,sub_self,sub_self]
  rw [sub_other he,sub_other he]
  exact hxy j ((mem_insert.mp hj).resolve_left he)

theorem separate (q : ι → ℝ) (W f : Bits ι → ℝ) (i : ι) :
    (1-2*q i)*together q W f =
      (1-q i)^2*together q W (fix f i false) - (q i)^2*together q W (fix f i true) +
      q i*(1-q i)*(together q (W ∘ toggle i) (fix f i true) -
                   together q (W ∘ toggle i) (fix f i false)) := by
  unfold together
  rw [cases_avg q i (fun x => f x*W x)]
  have he (v) : together q W (fix f i v) =
      (1-q i)*avg q (fun x => f (sub i v x)*W (sub i false x))+
      q i*avg q (fun x => f (sub i v x)*W (sub i true x)) := by
    rw [together,cases_avg q i]
    simp [fix,sub]
  have hh (v) : together q (W ∘ toggle i) (fix f i v) =
      (1-q i)*avg q (fun x => f (sub i v x)*W (sub i true x))+
      q i*avg q (fun x => f (sub i v x)*W (sub i false x)) := by
    rw [together,cases_avg q i]
    simp [fix,toggle,sub]
  unfold together at he hh
  rw [he,he,hh,hh]
  ring

theorem fixed_one (hq : q i = 1) (W f : Bits ι → ℝ) :
    together q W f = together q W (fix f i true) := by
  unfold together
  rw [cases_avg q i (fun x => f x*W x),cases_avg q i (fun x => fix f i true x*W x)]
  simp [hq,fix,sub]

theorem step_bound {u v r s t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) p) (hp : p ≤ 1/4)
    (he : (1-2*z)*t = (1-z)^2*u - z^2*v + z*(1-z)*(r-s))
    (hu : |u| ≤ a) (hv : |v| ≤ a) (hr : |r| ≤ b) (hs : |s| ≤ b) :
    |t| ≤ (1+4*p)*a+4*p*b := by
  have h0 := hz.1
  have h1 := hz.2
  have h2 : 0 ≤ 1-z := by linarith
  have ha := (abs_nonneg _).trans hu
  have hb := (abs_nonneg _).trans hr
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*z by linarith)
  rw [← abs_of_pos (show 0 < 1-2*z by linarith),← abs_mul,abs_of_pos (show 0 < 1-2*z by linarith),he]
  apply (abs_add_le _ _).trans
  refine le_trans (add_le_add (abs_sub _ _) le_rfl) ?_
  rw [abs_mul,abs_mul (z^2),abs_mul (z*(1-z)),abs_of_nonneg (sq_nonneg (1-z)),
    abs_of_nonneg (sq_nonneg z),abs_of_nonneg (mul_nonneg h0 h2)]
  have ht := (abs_sub r s).trans (add_le_add hr hs)
  have h₃ : (1-z)^2+z^2 ≤ (1-2*z)*(1+4*p) := by nlinarith
  have h₄ : z*(1-z)*2 ≤ (1-2*z)*(4*p) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (1-z)),mul_le_mul_of_nonneg_left hv
    (sq_nonneg z),mul_le_mul_of_nonneg_left ht (mul_nonneg h0 h2),
    mul_le_mul_of_nonneg_right h₃ ha,mul_le_mul_of_nonneg_right h₄ hb]

def price (p R : ℝ) (D : Finset ι) := (1+(4+4*R)*p)^D.card

theorem insert_bound (hp : p ∈ Set.Icc (0:ℝ) (1/4)) (hq : Limited p q)
    (hR : 0 ≤ R) {cost : ι → ℝ} (hc : ∀ i, 0 ≤ cost i)
    (hb : 0 ≤ b) (hD : Uses D f) (hf : ∀ x, |f x| ≤ 1)
    (h : ∀ S ⊆ D, |avg q (fun x => W (reverseAt S x))| ≤
       R^S.card * (b + ∑ i ∈ S, cost i)) :
    |together q W f| ≤ price p R D * (b + 4*R*p* ∑ i ∈ D, cost i) := by
  have hp' := hp.1
  induction D using Finset.induction_on generalizing f W b cost with
  | empty =>
    have he : f = fun _ => f (fun _ => false) := by
      funext x;apply hD; simp
    have hh := h ∅ (Subset.refl _)
    simp only [reverse_empty,card_empty,pow_zero,sum_empty,add_zero,one_mul] at hh
    rw [together,he,avg_scale,abs_mul]
    simpa [price] using mul_le_mul (hf (fun _ => false)) hh (abs_nonneg _) zero_le_one
  | @insert i D hi ih =>
    let u := ∑ j ∈ D, cost j
    let M := price p R D
    let Y := b + 4*R*p*u
    have hu : 0 ≤ u := sum_nonneg fun _ _ => hc _
    have hm : 0 ≤ M := by unfold M price;positivity
    have hy : 0 ≤ Y := by unfold Y; positivity
    have hz (v) : |together q W (fix f i v)| ≤ M*Y :=
      ih hc hb (hD.fix v) (fun x => hf _) fun S hs => h S (hs.trans (subset_insert _ _))
    have ht (v) : |together q (W ∘ toggle i) (fix f i v)| ≤ M*(R*(Y+cost i)) := by
      have h₁ : |together q (W ∘ toggle i) (fix f i v)| ≤ M*(R*(b+cost i)+4*R*p*(R*u)) := by
        have h₁' := ih (cost:=fun j => R*cost j) (fun _ => mul_nonneg hR (hc _))
          (mul_nonneg hR (add_nonneg hb (hc i))) (hD.fix v) (W:=W ∘ toggle i) (fun x => hf _)
        simp only [← Finset.mul_sum] at h₁'
        apply h₁'
        intro S hs
        have hd : i ∉ S := fun h => hi (hs h)
        have h' := h (insert i S) (insert_subset_insert i hs)
        simp only [Function.comp_apply,reverse_more hd]
        rw [card_insert_of_notMem hd,sum_insert hd,pow_succ] at h'
        exact h'.trans (le_of_eq (by ring))
      exact h₁.trans (le_of_eq (by unfold Y; ring))
    have he : price p R (insert i D) * (b + 4*R*p* ∑ j ∈ insert i D, cost j) =
        M*(1+(4+4*R)*p)*(Y+4*R*p*cost i) := by
      unfold M price Y u
      rw [sum_insert hi,card_insert_of_notMem hi,pow_succ];ring
    rw [he]
    have hx := hc i
    rcases hq i with hh|hh
    · apply (step_bound hh hp.2 (separate q W f i) (hz false) (hz true) (ht true) (ht false)).trans
      linarith only [show 0 ≤ M*(4+4*R)*p*(4*R*p*cost i) by positivity]
    rw [fixed_one hh]
    apply (hz true).trans
    exact mul_le_mul (le_mul_of_one_le_right hm (by simp; positivity)) (le_add_of_nonneg_right
      (by positivity)) hy (by positivity)

end Dyson.Core.Switches
