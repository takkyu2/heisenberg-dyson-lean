module
public import Dyson.Core.Sweeps.Debit

/-! An exponential spatial weight on products and on their
transposes. There is no union bound over possible starting sites. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

def steps (x y : Site L) : ℕ := Nat.find (show ∃ r, Near x y r from ⟨L,ball_all x y⟩)

theorem within (x y : Site L) : Near x y (steps x y) := Nat.find_spec _

theorem steps_le {x y : Site L} {r : ℕ} (h : Near x y r) : steps x y ≤ r :=
  Nat.find_min' _ h

@[simp] theorem steps_self (x : Site L) : steps x x = 0 :=
  Nat.eq_zero_of_le_zero (steps_le (Near.self _ _))

theorem steps_symm (x y : Site L) : steps x y = steps y x :=
  le_antisymm (steps_le (within y x).symm) (steps_le (within x y).symm)

theorem steps_triangle (x y z : Site L) : steps x z ≤ steps x y + steps y z :=
  steps_le ((within x y).trans (within y z))

theorem steps_tip (e : Edge L) : steps e.1 (tip e) ≤ 1 := by
  apply steps_le
  refine near_iff.mpr ⟨Pi.single e.2 1,?_,?_⟩
  · intro i
    by_cases h : i = e.2 <;> simp [h,Pi.single_eq_of_ne]
  · unfold tip
    congr 1
    funext i
    by_cases h : i = e.2 <;> simp [proj,h,unitStep,Pi.single_eq_of_ne]

structure Amplify (K U : M (Site L)) : Prop where
  kernel : ∀ i j, 0 ≤ K i j
  major : Below 1 U
  estimate : ∀ i j, 2^steps i j * K i j ≤ U i j

variable {K U H V : M (Site L)}

theorem Amplify.one (L : ℕ) [NeZero L] : Amplify (1 : M (Site L)) 1 := by
  refine ⟨Submarkov.one.nonneg,Below.refl Submarkov.one.nonneg,fun i j => ?_⟩
  by_cases h : i = j <;> simp [h]

theorem Amplify.transpose (h : Amplify K U) : Amplify Kᵀ Uᵀ :=
  ⟨fun _ _ => h.kernel _ _,fun i j => by
    rw [← transpose_one (n := Site L),transpose_apply]; exact h.major _ _,
    fun i j => by rw [steps_symm]; exact h.estimate _ _⟩

theorem Amplify.mul (h : Amplify K U) (g : Amplify H V) : Amplify (K*H) (U*V) where
  kernel := ((Below.refl h.kernel).mul (Below.refl g.kernel)).nonneg
  major := by simpa only [one_mul] using h.major.mul g.major
  estimate i j := by
    rw [Matrix.mul_apply,Finset.mul_sum,Matrix.mul_apply]
    refine sum_le_sum fun l _ => ?_
    calc
      _ ≤ 2^(steps i l + steps l j) * (K i l * H l j) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (steps_triangle i l j))
          (mul_nonneg (h.kernel _ _) (g.kernel _ _))
      _ = (2^steps i l * K i l) * (2^steps l j * H l j) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul (h.estimate _ _) (g.estimate _ _)
        (mul_nonneg (by positivity) (g.kernel _ _)) (h.major.top _ _)

theorem Amplify.escape (h : Amplify K U) (x : Site L) (r : ℕ) :
    2^r * leak (K x) x r ≤ ∑ j, U x j := by
  rw [leak,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · rw [mul_zero]; exact h.major.top _ _
  · next hj =>
    have hd : r ≤ steps x j := le_of_not_ge fun he => hj ((within x j).mono he)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd)
      (h.kernel _ _)).trans (h.estimate _ _)

end Dyson.Core.Sweeps
