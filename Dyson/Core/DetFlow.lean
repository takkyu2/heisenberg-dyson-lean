module
public import Dyson.Core.RankOne

/-! Continuous-time rank-one updates. The directional derivative of
each determinant test in the direction of a gate is its *finite*
difference, including at singular matrices. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix NormedSpace
open scoped Matrix.Norms.Operator

abbrev CM (α : Type) := Matrix α α ℂ

variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E]
  [Fintype ι] [DecidableEq ι]

def test (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) (X : CM α) :=
  (D + P*X*Q).det

omit [DecidableEq α] in
theorem entry_diff (i j : α) : Differentiable ℂ (fun X : CM α => X i j) :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiable

omit [DecidableEq α] in
theorem test_diff (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) :
    Differentiable ℂ (test D P Q) := by
  have he (i j : ι) : Differentiable ℂ (fun X : CM α => (D + P*X*Q) i j) := by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    refine (differentiable_const _).add (Differentiable.fun_sum (fun k _ =>
      Differentiable.mul (Differentiable.fun_sum (fun l _ =>
        (differentiable_const _).mul (entry_diff l k))) (differentiable_const _)))
  unfold test
  simp only [Matrix.det_apply']
  refine Differentiable.fun_sum (fun σ _ => (differentiable_const _).mul ?_)
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (he (σ i) i).mul ih

omit [DecidableEq α] in
theorem test_direction (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ)
    {X Y : CM α} (h : Linked X Y) :
    fderiv ℂ (test D P Q) X (Y-X) = test D P Q Y - test D P Q X := by
  have hm : HasDerivAt (fun t : ℂ => blend t X Y) (Y-X) 0 := by
    have ht := ((((hasDerivAt_id' (0:ℂ)).const_sub 1).smul_const X).add
      ((hasDerivAt_id' (0:ℂ)).smul_const Y))
    convert ht using 1 <;> try rfl
    simp only [neg_smul, one_smul]; abel
  have hd := (test_diff D P Q (blend 0 X Y)).hasFDerivAt.comp_hasDerivAt 0 hm
  have hb : blend 0 X Y = X := by simp [blend]
  have hf : (test D P Q ∘ fun t => blend t X Y) =
      fun t => (1-t)*test D P Q X+t*test D P Q Y := funext fun t => det_gate h t D P Q
  rw [hb,hf] at hd
  have ht := ((((hasDerivAt_id' (0:ℂ)).const_sub 1).mul_const (test D P Q X)).add
    ((hasDerivAt_id' (0:ℂ)).mul_const (test D P Q Y)))
  apply hd.unique
  convert ht using 1
  ring

def gen (F : E → CM α) := ∑ e, (F e-1)

def flow (F : E → CM α) (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) (t : ℂ) :=
  Complex.exp (t * Fintype.card E) * test D P Q (exp (t • gen F))

theorem test_flow_deriv {F : E → CM α} (h : ∀ e, Linked 1 (F e))
    (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) (t : ℂ) :
    HasDerivAt (fun z : ℂ => test D P Q (exp (z • gen F)))
      (∑ e, (test D (P * F e) Q (exp (t • gen F)) - test D P Q (exp (t • gen F)))) t := by
  let X := exp (t • gen F)
  have hu := (test_diff D P Q X).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (gen F) t)
  convert hu using 1 <;> try rfl
  change _ = fderiv ℂ (test D P Q) X (gen F * X)
  rw [gen, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [sub_mul, one_mul]
  have hh : Linked X (F e * X) := by simpa only [one_mul] using (h e).right X
  rw [test_direction D P Q hh]
  simp only [test, Matrix.mul_assoc]
  rfl

theorem flow_deriv {F : E → CM α} (h : ∀ e, Linked 1 (F e))
    (D : CM ι) (P : Matrix ι α ℂ) (Q : Matrix α ι ℂ) (t : ℂ) :
    HasDerivAt (flow F D P Q) (∑ e, flow F D (P*F e) Q t) t := by
  have he := (((hasDerivAt_id' t).mul_const (Fintype.card E:ℂ)).cexp).mul
    (test_flow_deriv h D P Q t)
  convert he using 1 <;> try rfl
  simp only [flow, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  ring

end Dyson.Core.Network
