module
public import Dyson.Core.Bridge.Sample

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}
variable {τ A : ℝ}
open Dilute Filter Topology
variable {m U R : ℕ}
variable {P : Finset (Finset (Site L))} {g E : Site L → ℝ}


/-- A partition with the volume and diameter bounds of the stated boxes. -/
structure Cells (R : ℕ) (P : Finset (Finset (Site L))) : Prop where
  split : ∀ g : Site L → ℝ, ∑ D ∈ P, ∑ x ∈ D, g x = ∑ x, g x
  volume : ∀ D ∈ P, (R:ℝ)^3/8 ≤ D.card
  width : ∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, Near x y (4*R)

def Centered (P : Finset (Finset (Site L))) (f : Site L → ℝ) :=
  ∀ D ∈ P, ∑ x ∈ D, f x = 0

def cellMean (D : Finset (Site L)) (g : Site L → ℝ) := (∑ x ∈ D, g x) / D.card

omit [NeZero L] in
theorem mean_bound (D : Finset (Site L)) (hg : ∀ i, |g i| ≤ 1) :
    |cellMean D g| ≤ 1 := by
  by_cases hd : D.card = 0
  · simp [cellMean,hd]
  rw [cellMean,abs_div,abs_of_nonneg (Nat.cast_nonneg D.card : (0:ℝ) ≤ D.card),div_le_iff₀ (by positivity),one_mul]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i (_ : i ∈ D) => hg i)).trans_eq (by simp))

theorem move_iter (he : ∀ x, 0 ≤ E x)
    (hg : ∀ x y, Near x y 1 → |g x - g y| ≤ E x) (v : Point) :
    ∑ x, |g (x+proj L v) - g x| ≤ taxi v 0 * ∑ x, E x := by
  induction hn : taxi v 0 using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h0 : v = 0
    · subst v; simp; exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun x _ => he x)
    obtain ⟨y,hvy,_,hy⟩ := towards h0
    rw [hn] at hy
    have hz (x : Site L) : |g (x+proj L v)-g x| ≤ E (x+proj L v) + |g (x+proj L y)-g x| :=
      (abs_sub_le _ (g (x+proj L y)) _).trans (add_le_add_left
        (hg _ _ ((project_near L hvy.short).move x)) _)
    apply (sum_le_sum (fun x _ => hz x)).trans
    rw [sum_add_distrib,show ∑ x, E (x+proj L v) = ∑ x, E x from
      Equiv.sum_comp (Equiv.addRight (proj L v)) E]
    apply (add_le_add le_rfl (ih _ hy y rfl)).trans
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1+taxi y 0 ≤ n by omega))
      (sum_nonneg fun x _ => he x)

theorem move_all (he : ∀ x, 0 ≤ E x)
    (hg : ∀ x y, Near x y 1 → |g x - g y| ≤ E x) (r : ℕ) :
    ∑ x, ∑ y ∈ ball x r, |g y - g x| ≤ vol r * (3*r) * ∑ x, E x := by
  apply le_trans (b := ∑ x, ∑ v ∈ cube 0 r, |g (x+proj L v) - g x|)
  · apply sum_le_sum; intro i _
    unfold Dyson.Core.Geometry.ball
    exact sum_image_le_of_nonneg fun y _ => abs_nonneg _
  rw [sum_comm]
  apply le_trans (b := ∑ _v ∈ cube 0 r, (3*(r:ℝ)) * ∑ x, E x)
  · refine sum_le_sum fun v hv => (move_iter he hg v).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast taxibound (mem_cube.mp hv).symm)
      (sum_nonneg fun x _ => he x)
  simp only [sum_const,nsmul_eq_mul,cube_card,vol]
  push_cast; exact le_of_eq (by ring)

theorem Cells.osc (h : Cells R P) (hr : 0 < R) (he : ∀ x, 0 ≤ E x)
    (hg : ∀ x y, Near x y 1 → |g x - g y| ≤ E x) :
    ∑ D ∈ P, ∑ x ∈ D, |g x - cellMean D g| ≤ 70000*R * ∑ x, E x := by
  have hR : (0:ℝ) < R := by positivity
  have hv : vol (4*R) ≤ 729*(R:ℝ)^3 := by
    have hv := vol_scale hr 4
    norm_num at hv
    exact hv
  let A (x : Site L) := ∑ y ∈ ball x (4*R), |g y - g x|
  apply le_trans (b := ∑ D ∈ P, ∑ x ∈ D, A x / ((R:ℝ)^3/8))
  · refine sum_le_sum fun D hD => sum_le_sum fun x hx => ?_
    have hc := h.volume D hD
    have hd : 0 < (D.card:ℝ) := lt_of_lt_of_le (by positivity) hc
    apply le_trans (b := A x / D.card) _ (div_le_div_of_nonneg_left
      (sum_nonneg fun _ _ => abs_nonneg _) (by positivity) hc)
    have hab : (∑ y ∈ D, (g y - g x)) / D.card = cellMean D g - g x := by
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,cellMean,sub_div]
      rw [mul_div_cancel_left₀ _ hd.ne']
    rw [abs_sub_comm,← hab,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (fun y hy => h.width D hD x hx y hy)
        (fun _ _ _ => abs_nonneg _))) hd.le
  rw [h.split,← sum_div,div_le_iff₀ (by positivity)]
  refine (move_all he hg (4*R)).trans ?_
  push_cast
  have hp : 0 ≤ ∑ i, E i := sum_nonneg fun i _ => he i
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (show (0:ℝ) ≤ 3*(4*R) by positivity)) hp
  exact h'.trans (by nlinarith [show 0 ≤ (R:ℝ)^4 * ∑ i, E i by positivity])

end Dyson.Core.Bridge
