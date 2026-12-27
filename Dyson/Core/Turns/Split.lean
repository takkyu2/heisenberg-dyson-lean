module
public import Dyson.Core.Turns.Renew

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {S : Finset α} {A B F : Curve α}

theorem split_det (hu : IsUnit (1-T S K).det) :
    (skip S).det*(1-K).det = (1-T S K).det*(1-R S K).det := by
  have he : takeM S * gate S = takeM S := by rw [takeM,Matrix.smul_mul,gate_sq]
  have ht : (1-R S K).det = (1-G S K*takeM S).det := by
    rw [R,Matrix.mul_assoc,det_one_sub_mul_comm,Matrix.mul_assoc,he]
  rw [ht,← det_mul,← det_mul,Matrix.mul_sub (1-T S K),← Matrix.mul_assoc,G,
    Matrix.mul_nonsing_inv _ hu,one_mul,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,T,skip]
  congr 1
  abel

theorem reg_left (h : Regular A K X Y) (P : M α) :
    Regular (fun x => P*A x) (P*K) (P*X) (P*Y) := by
  simpa using (Regular.fixed P).mul h

theorem reg_right (h : Regular A K X Y) (P : M α) :
    Regular (fun x => A x*P) (K*P) (X*P) (Y*P) := by
  simpa using h.mul (Regular.fixed P)

theorem reg_T (h : Regular A K X Y) (S : Finset α) :
    Regular (fun x => T S (A x)) (T S K) (T S X) (T S Y) := reg_left h _

theorem reg_m (h : Regular A K X Y) :
    Regular (fun x => 1-A x) (1-K) (-X) (-Y) := by
  simpa only [sub_eq_add_neg,zero_add] using (Regular.fixed 1).add h.neg

theorem reg_R (h : Regular A K X Y) (hu : IsUnit (1-T S K).det) :
    Regular (fun x => R S (A x)) (R S K) (derivative S K X) (curvature S K X Y) := by
  have he := (reg_m (reg_T h S)).inv hu
  simp only [Matrix.mul_neg,Matrix.neg_mul,neg_neg,sub_neg_eq_add] at he
  have hx := reg_right (reg_left he (gate S)) (takeM S)
  simpa only [R,G,derivative,curvature,restricted,spread,past,Matrix.add_mul,Matrix.smul_mul] using hx

theorem speed_log {x : ℝ} (h : Speed A X x) (hu : IsUnit (1-A x).det) :
    HasDerivAt (fun y => (1-A y).det) ((1-A x).det * -first (A x) X) x := by
  simpa only [zero_sub,Matrix.neg_mul,Matrix.trace_neg,Flight.first] using
    ((Speed.fixed 1 x).sub h).det hu

theorem first_speed (h : Regular A K X Y) (hu : IsUnit (1-K).det) :
    HasDerivAt (fun x => first (A x) (Slope A x)) (second K X Y) 0 := by
  have ht := (reg_m h).speed
  have he := ht.inverse (by simpa [h.1] using hu)
  simpa only [Flight.first,second,Matrix.mul_neg,Matrix.neg_mul,neg_neg,h.1,h.2.1,← Matrix.mul_assoc] using
    (h.2.2.2.mul he).trace

theorem split_point {x : ℝ} (h : Speed A X x)
    (h₁ : Speed (fun y => T S (A y)) U x) (h₂ : Speed (fun y => R S (A y)) W x)
    (hu : IsUnit (1-A x).det) (ht : IsUnit (1-T S (A x)).det) (hr : IsUnit (1-R S (A x)).det) :
    first (A x) X = first (T S (A x)) U + first (R S (A x)) W := by
  have hp := ((speed_log h hu).const_mul (skip S).det).unique
    (((speed_log h₁ ht).fun_mul (speed_log h₂ hr)).congr_of_eventuallyEq
      (by filter_upwards [((Speed.fixed 1 x).sub h₁).unit ht] with y hy; exact split_det hy))
  apply mul_left_cancel₀ (mul_ne_zero (skip_unit S).ne_zero hu.ne_zero)
  rw [split_det ht]
  rw [← mul_assoc,split_det ht] at hp
  linarith

theorem split_log (h : Regular A K X Y) (hu : IsUnit (1-K).det)
    (ht : IsUnit (1-T S K).det) (hr : IsUnit (1-R S K).det) :
    first K X = first (T S K) (T S X) + first (R S K) (derivative S K X) ∧
    second K X Y = second (T S K) (T S X) (T S Y) +
      second (R S K) (derivative S K X) (curvature S K X Y) := by
  have h₁ := reg_T h S
  have h₂ := reg_R h ht
  have hm := (first_speed h₁ ht).add (first_speed h₂ hr)
  have hs := first_speed h hu
  rw [← h.1] at hu ht hr
  refine ⟨by simpa [h.1] using split_point h.speed h₁.speed h₂.speed hu ht hr,hs.unique ?_⟩
  apply hm.congr_of_eventuallyEq
  filter_upwards [h.2.2.1,h₁.2.2.1,h₂.2.2.1,((Speed.fixed 1 0).sub h.speed).unit hu,
    ((Speed.fixed 1 0).sub h₁.speed).unit ht,((Speed.fixed 1 0).sub h₂.speed).unit hr]
    with y hy h₁' h₂' hu' ht' hr'
  exact split_point hy h₁' h₂' hu' ht' hr'

end Dyson.Core.Turns
