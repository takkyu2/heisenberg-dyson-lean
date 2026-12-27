module
public import Dyson.Core.Revelation.Differentiate

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def hinge (x : ℝ) := max x 0 ^ 2
def window (a x : ℝ) := hinge (4*a-x) - 2*hinge (3*a-x) + hinge (2*a-x)

variable {u v w t y a : ℝ}

theorem opened (hx : x ≤ 2*a) (ha : 0 ≤ a) : window a x = 2*a^2 := by
  rw [window,hinge,hinge,hinge,max_eq_left (by linarith),max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

theorem shut (hx : 4*a ≤ x) (ha : 0 ≤ a) : window a x = 0 := by
  rw [window,hinge,hinge,hinge,max_eq_right (by linarith),max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

theorem screen (a : ℝ) (ha : 0 ≤ a) (x : ℝ) : window a x ∈ Set.Icc 0 (2*a^2) := by
  by_cases h₁ : x ≤ 2*a
  · rw [opened h₁ ha]; exact ⟨by positivity,le_rfl⟩
  by_cases h₂ : 4*a ≤ x
  · rw [shut h₂ ha]; exact ⟨le_rfl,by positivity⟩
  rw [window,hinge,hinge,hinge,max_eq_left (by linarith),max_eq_right (b:=0)
    (a:=2*a-x) (by linarith)]
  by_cases h : x ≤ 3*a
  · rw [max_eq_left (by linarith)]
    constructor <;> nlinarith [sq_nonneg (2*a-x),sq_nonneg (3*a-x)]
  rw [max_eq_right (by linarith)]
  constructor <;> nlinarith [sq_nonneg (4*a-x)]

theorem hinge_step (hu : 0 ≤ u) (ha : 0 ≤ a) (hx : x+u ≤ a) :
    |hinge (x+u)-hinge x| ≤ 2*a*u := by
  rw [hinge,hinge]
  rcases le_total 0 x with he|he
  · rw [max_eq_left (by linarith),max_eq_left he,abs_of_nonneg (by nlinarith)]
    nlinarith
  rw [max_eq_right he]
  rcases le_total 0 (x+u) with hf|hf
  · rw [max_eq_left hf,abs_of_nonneg (by nlinarith)]; nlinarith
  rw [max_eq_right hf,sub_self,abs_zero]
  exact mul_nonneg (by linarith) hu

theorem hinge_second (hu : 0 ≤ u) (hv : 0 ≤ v) (x : ℝ) :
    |hinge (x+u+v)-hinge (x+v)-hinge (x+u)+hinge x| ≤ 2*u*v := by
  have hw : 0 ≤ u*v := mul_nonneg hu hv
  by_cases h : 0 ≤ x
  · simp only [hinge,max_eq_left h,max_eq_left (show 0 ≤ x+u by linarith),
      max_eq_left (show 0 ≤ x+v by linarith),max_eq_left (show 0 ≤ x+u+v by linarith)]
    rw [abs_le]; constructor <;> linarith
  by_cases h' : x+u+v ≤ 0
  · simp only [hinge,max_eq_right h',max_eq_right (show x ≤ 0 by linarith),
      max_eq_right (show x+u ≤ 0 by linarith),max_eq_right (show x+v ≤ 0 by linarith)]
    rw [abs_le]; constructor <;> linarith
  rw [hinge,hinge,hinge,hinge,max_eq_left (by linarith),max_eq_right (a:=x) (by linarith)]
  simp only [max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (x+u),sq_nonneg (x+v),sq_nonneg (x+u+v),mul_self_nonneg x]

theorem window_first (ha : 0 ≤ a) (hu : 0 ≤ u) (hx : u ≤ x) :
    |window a x - window a (x-u)| ≤ 24*a*u := by
  have he (r : ℝ) (hr : 0 ≤ r*a) :
      -(2*(r*a)*u) ≤ hinge (r*a-(x-u))-hinge (r*a-x) ∧
      hinge (r*a-(x-u))-hinge (r*a-x) ≤ 2*(r*a)*u := by
    rw [show r*a-(x-u) = r*a-x+u by ring]
    exact abs_le.mp (hinge_step hu hr (by linarith))
  rw [window,window,abs_le]
  constructor <;> linarith [he 4 (by positivity),he 3 (by positivity),he 2 (by positivity)]

theorem window_second (hu : 0 ≤ u) (hv : 0 ≤ v) (a x : ℝ) :
    |(window a x - window a (x-v)) - (window a (x-u) - window a (x-u-v))| ≤ 8*u*v := by
  unfold window
  simp only [show ∀ r : ℝ, r-(x-u-v) = r-x+u+v from fun _ => by ring,
    show ∀ r v : ℝ, r-(x-v) = r-x+v from fun _ _ => by ring]
  rw [abs_le]; constructor <;>
    linarith [abs_le.mp (hinge_second hu hv (4*a-x)),abs_le.mp (hinge_second hu hv (3*a-x)),
      abs_le.mp (hinge_second hu hv (2*a-x))]

end Dyson.Core.Revelation
