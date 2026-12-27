module
public import Dyson.Core.Windows.Shift

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

theorem adjoint (B : ℕ) [NeZero B] (f g : Site L → ℝ) :
    ∑ x, blur B f x * g x = ∑ y, blur B (fun x => g (-x)) (-y) * f y := by
  simp only [blur,div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (liftPoint L j)) (fun y =>
    g (-(-y+liftPoint L j))*f y)]
  exact sum_congr rfl fun x _ => by simp [mul_comm]

theorem centered_bound (σ : Spin (Site L)) (x) : |centeredSpin σ x| ≤ 1 := by
  have hv := volume_pos L
  have hu := mag_bound σ
  rw [volume,Nat.cast_pow] at hu
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos hv]
  have ht : |mag σ| / (L:ℝ)^3 ≤ 1/2 := (div_le_iff₀ hv).mpr (by linarith)
  simp only [charge_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem approx (hk : Frame R k) (hf : ∀ i, |f i| ≤ 1)
    (h : ∀ x y, k x = k y → |f x-f y| ≤ c) (σ : Spin (Site L)) :
    ∑ x, f x * centeredSpin σ x ≤ variation k σ + (L:ℝ)^3*c := by
  have he (i : ι) : ∃ x, k x = i := by
    obtain ⟨x,hx⟩ := card_pos.mp (hk.card_pos i)
    exact ⟨x,(cell_iff _ _ _).mp hx⟩
  choose u hu using he
  have ht := dual_variation k σ (fun i => f (u i)) (fun i => hf _)
  refine le_trans ?_ (add_le_add ht le_rfl)
  rw [← Nat.cast_pow,← volume L,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [add_comm,← sub_le_iff_le_add,← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (centered_bound σ x)).trans (h _ _ (hu _).symm)

def variance (B : ℕ) [NeZero B] (σ : Spin (Site L)) :=
  ∑ x, (blur B (centeredSpin σ) x)^2

theorem variation_bound (B : ℕ) [NeZero B] (hk : Frame R k) (σ : Spin (Site L)) :
    variance B σ ≤ variation k σ + (L:ℝ)^3*(24*R/B) := by
  unfold variance
  simp only [sq]
  rw [adjoint B]
  have he := blur_bound B (centered_bound σ)
  apply approx hk (fun x => blur_bound B (fun y => he (-y)) (-x))
  intro x y h
  have hn : Near (-x) (-y) (4*R) := by
    simpa [add_assoc,add_left_comm,add_comm] using (hk.short x y h).symm.move (-x + -y)
  refine (short_sum (by positivity) (blur_step B (fun y => he (-y))) hn).trans_eq ?_
  push_cast; ring

end Dyson.Core.Windows
