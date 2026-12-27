module
public import Dyson.Core.Packing.Thermal
public import Dyson.Core.Boxes.Uniform

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

omit [NeZero L] in
theorem short_sum {n : ℕ} (hc : 0 ≤ c)
    (hf : ∀ x i, |f x - f (x+unitStep L i)| ≤ c)
    {x y : Site L} (h : Near x y n) : |f x-f y| ≤ 3*n*c := by
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  let rec he (u w : Point) : |f (x+proj L u)-f (x+proj L w)| ≤ taxi u w * c := by
    by_cases h : u=w
    · subst u; rw [sub_self,abs_zero]; positivity
    obtain ⟨z,hz,_,ht⟩ := towards h
    have hu : |f (x+proj L u)-f (x+proj L z)| ≤ c := by
      obtain ⟨i,hi|hi⟩ := step_project L hz
      · rw [hi, ← add_assoc]; exact hf _ _
      · rw [abs_sub_comm,hi,← add_assoc]; exact hf _ _
    have ht' : (1:ℝ)+taxi z w ≤ taxi u w := by rw [add_comm]; exact_mod_cast Nat.succ_le_of_lt ht
    rw [← sub_add_sub_cancel (f (x+proj L u)) (f (x+proj L z)) (f (x+proj L w))]
    exact (abs_add_le _ _).trans ((add_le_add hu (he z w)).trans (by
      simpa [add_mul] using mul_le_mul_of_nonneg_right ht' hc))
  termination_by taxi u w
  decreasing_by exact ht
  have hu := he 0 v
  rw [map_zero,add_zero] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast taxibound hv) hc)

def blur (R : ℕ) [NeZero R] (f : Site L → ℝ) (x : Site L) :=
  (∑ j : Site R, f (x + liftPoint L j)) / (R:ℝ)^3

omit [NeZero L] in
theorem blur_bound (R : ℕ) [NeZero R] (hf : ∀ i, |f i| ≤ c) (x : Site L) :
    |blur R f x| ≤ c := by
  rw [blur, abs_div, abs_of_pos (volume_pos R), div_le_iff₀ (volume_pos R)]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => hf (x+liftPoint L i)).trans_eq (by simp [mul_comm]))

theorem extend_point (L : ℕ) {j : Site R} {a : Fin 3} (ha : j a ≠ -1) :
    liftPoint L (j+unitStep R a) = liftPoint L j + unitStep L a := by
  funext b
  by_cases h : b=a
  · subst b
    simp only [liftPoint,Pi.add_apply,unitStep,Pi.single_eq_same,next_val ha,Nat.cast_add,Nat.cast_one]
  · simp [liftPoint,unitStep,h]

omit [NeZero L] in
theorem blur_step (R : ℕ) [NeZero R] (hf : ∀ x, |f x| ≤ 1) (x : Site L) (i : Fin 3) :
    |blur R f x-blur R f (x+unitStep L i)| ≤ 2/R := by
  have hc : (∑ j : Site R, if j i = -1 then (1:ℝ) else 0) = (R:ℝ)^2 := by
    exact_mod_cast plane_size R i
  rw [blur,blur,← sub_div,abs_div,abs_of_pos (volume_pos R),div_le_iff₀ (volume_pos R),
    show 2/(R:ℝ)*R^3 = 2*(R:ℝ)^2 by field_simp,← hc,Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.addRight (unitStep R i)) (fun j => f (x+liftPoint L j)),
    ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  split
  · rw [mul_one]; exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (by norm_num))
  next h =>
    rw [Equiv.coe_addRight,extend_point L h,← add_assoc,add_right_comm,sub_self,abs_zero,mul_zero]

end Dyson.Core.Windows
