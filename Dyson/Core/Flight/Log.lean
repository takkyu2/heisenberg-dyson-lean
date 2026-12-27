module
public import Dyson.Core.Flight.Regular
public import Dyson.Core.Revelation.Ratio

@[expose] public section
noncomputable section
namespace Dyson.Core.Flight
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j : α}
variable {K X Y P U W : M α} {f g : α → ℝ} {r z a b c u v w : ℝ} {n : ℕ}


variable {A B : Curve α}

def first (K X : M α) := trace (X*(1-K)⁻¹)

def second (K X Y : M α) :=
  trace (Y*(1-K)⁻¹ + X*(1-K)⁻¹*X*(1-K)⁻¹)

def normalized (A : Curve α) (x : ℝ) := (A x).det / (A 0).det

theorem Regular.det (h : Regular A K X Y) (hu : IsUnit K.det) :
    deriv (normalized A) 0 = trace (X*K⁻¹) ∧
    iteratedDeriv 2 (normalized A) 0 =
      trace (X*K⁻¹)^2 + trace (Y*K⁻¹-X*K⁻¹*X*K⁻¹) := by
  rw [← h.1] at hu
  let f (x : ℝ) := normalized A x
  have hn : f 0 = 1 := div_self hu.ne_zero
  have hd : HasDerivAt f (trace (X*K⁻¹)) 0 := by
    have he := (h.speed.det hu).div_const (A 0).det
    rw [mul_div_cancel_left₀ _ hu.ne_zero,h.1] at he
    simpa only [f,normalized,h.1] using he
  refine ⟨hd.deriv,?_⟩
  have hf : deriv f =ᶠ[𝓝 0] fun x => f x * trace (Slope A x * (A x)⁻¹) := by
    filter_upwards [h.2.2.1,h.speed.unit hu] with x hx hx'
    have he := ((hx.det hx').div_const (A 0).det).deriv
    change deriv f x = _
    exact he.trans (by unfold f normalized; ring)
  have ht := (h.2.2.2.mul (h.speed.inverse hu)).trace
  have hh := (hd.fun_mul ht).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  apply (hf.deriv_eq).trans
  rw [hh]
  simp only [h.1,h.2.1,hn,one_mul,Matrix.mul_neg,← Matrix.mul_assoc,sub_eq_add_neg,sq]

theorem Regular.log (h : Regular A K X Y) (hu : IsUnit (1-K).det) :
    deriv (normalized (fun y => 1-A y)) 0 = -first K X ∧
    iteratedDeriv 2 (normalized (fun y => 1-A y)) 0 = (first K X)^2 - second K X Y := by
  simpa only [zero_add,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
    Matrix.trace_neg,Matrix.trace_sub,Matrix.trace_add,neg_sq,first,second,
    sub_eq_add_neg,neg_add] using (((Regular.fixed 1).add h.neg).det
      (by rw [← sub_eq_add_neg]; exact hu))

theorem Regular.compensator (h : Regular A K X Y) (hu : IsUnit (1-K).det) :
    Revelation.compensator (normalized (fun y => 1-A y)) = first K X ^2 + second K X Y := by
  rw [Revelation.compensator,(h.log hu).1,(h.log hu).2]; ring

end Dyson.Core.Flight
