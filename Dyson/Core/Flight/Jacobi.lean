module
public import Dyson.Core.Flight.Budget

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


abbrev Curve (α : Type) := ℝ → M α

variable {A B : Curve α} {x : ℝ}
def Speed (A : Curve α) (X : M α) (x : ℝ) :=
  ∀ i j, HasDerivAt (fun y => A y i j) (X i j) x

theorem Speed.fixed (K : M α) (x : ℝ) : Speed (fun _ => K) 0 x :=
  fun _ _ => hasDerivAt_const _ _

theorem Speed.sub (h : Speed A X x) (k : Speed B Y x) :
    Speed (fun y => A y-B y) (X-Y) x := fun i j => (h i j).sub (k i j)

theorem Speed.mul (h : Speed A X x) (k : Speed B Y x) :
    Speed (fun y => A y*B y) (X*B x+A x*Y) x := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (h i l).fun_mul (k l j)

theorem Speed.trace (h : Speed A X x) :
    HasDerivAt (fun y => Matrix.trace (A y)) (Matrix.trace X) x :=
  HasDerivAt.fun_sum fun i _ => h i i

theorem Speed.identity (h : Speed A X x) (ha : A x = 1) :
    HasDerivAt (fun y => det (A y)) (Matrix.trace X) x := by
  let f (σ : Equiv.Perm α) := ((σ.sign:ℤ):ℝ) *
    ∑ i, (∏ j ∈ univ.erase i, A x (σ j) j) • X (σ i) i
  have hf : ∑ σ, f σ = Matrix.trace X := by
    rw [Fintype.sum_eq_single (1 : Equiv.Perm α)]
    · simp [f,Matrix.trace,show ∀ i, A x i i = 1 from fun i => by rw [ha,Matrix.one_apply_eq]]
    intro σ hσ
    have ht (i : α) : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hn
      apply hσ
      ext j
      by_cases hj : j = i
      · subst j
        by_contra hh
        exact hh (σ.injective (hn _ hh))
      exact hn j hj
    unfold f
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i _
    obtain ⟨j,hj,he⟩ := ht i
    rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (by simp [ha,he]),zero_smul]
  rw [← hf]
  simp only [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  have hm := HasDerivAt.finsetProd (u := univ) (fun i _ => h (σ i) i)
  simpa only [Finset.prod_apply] using hm.const_mul ((σ.sign:ℤ):ℝ)

theorem Speed.det (h : Speed A X x) (ha : IsUnit (A x).det) :
    HasDerivAt (fun y => Matrix.det (A y))
      ((A x).det * Matrix.trace (X*(A x)⁻¹)) x := by
  have hb := h.mul (Speed.fixed (A x)⁻¹ x)
  simp only [Matrix.mul_zero,add_zero] at hb
  have hh := (hb.identity (Matrix.mul_nonsing_inv _ ha)).const_mul (A x).det
  simp only [det_mul,det_nonsing_inv,Ring.inverse_eq_inv,mul_left_comm (A x).det, mul_inv_cancel₀ ha.ne_zero,
    mul_one] at hh
  exact hh

theorem Speed.diff_det (h : Speed A X x) :
    DifferentiableAt ℝ (fun y => Matrix.det (A y)) x := by
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  exact DifferentiableAt.const_mul
    (by
      have h₀ := HasDerivAt.finsetProd (u := univ) (fun i _ => h (σ i) i)
      apply h₀.differentiableAt.congr_of_eventuallyEq
      filter_upwards with y
      simp only [Finset.prod_apply]) _

theorem Speed.unit (h : Speed A X x) (hu : IsUnit (A x).det) :
    ∀ᶠ y in 𝓝 x, IsUnit (A y).det :=
  h.diff_det.continuousAt.eventually (isOpen_ne.mem_nhds hu.ne_zero) |>.mono fun _ => isUnit_iff_ne_zero.mpr

theorem Speed.inverse (h : Speed A X x) (ha : IsUnit (A x).det) :
    Speed (fun y => (A y)⁻¹) (-((A x)⁻¹*X*(A x)⁻¹)) x := by
  let B : Curve α := fun y => (A y)⁻¹
  let V : M α := Matrix.of fun i j => deriv (fun y => B y i j) x
  have hv : Speed B V x := by
    intro i j
    change HasDerivAt _ (deriv (fun y => B y i j) x) _
    apply DifferentiableAt.hasDerivAt
    simp only [B,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,adjugate_apply]
    apply (h.diff_det.inv ha.ne_zero).mul
    apply Speed.diff_det (X := X.updateRow j 0)
    intro u v
    simp only [Matrix.updateRow_apply]
    split
    · exact hasDerivAt_const _ _
    exact h _ _
  have ht := h.mul hv
  have hzero : X*B x+A x*V = 0 := by
    ext i j
    exact (ht i j).unique ((hasDerivAt_const _ ((1:M α) i j)).congr_of_eventuallyEq
      (by filter_upwards [h.unit ha] with y hy; simp [B,Matrix.mul_nonsing_inv _ hy]))
  have he : V = -((A x)⁻¹*X*(A x)⁻¹) := by
    have hc := congrArg ((A x)⁻¹ * ·) hzero
    simp only [Matrix.mul_add,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ha,one_mul,
      Matrix.mul_zero,B] at hc
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hc)
  rwa [← he]

end Dyson.Core.Flight
