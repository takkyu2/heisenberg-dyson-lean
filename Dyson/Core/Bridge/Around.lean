module
public import Dyson.Core.Bridge.Exit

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

variable {E : Site L → ℝ} {a b r d : ℕ}

def around (r : ℕ) (E : Site L → ℝ) (x : Site L) := ∑ j ∈ ball x r, E j

omit [NeZero L] in
theorem around_pos (he : ∀ x, 0 ≤ E x) (r : ℕ) (x : Site L) : 0 ≤ around r E x :=
  sum_nonneg fun _ _ => he _

omit [NeZero L] in
theorem around_mono (he : ∀ x, 0 ≤ E x) (h : Near x y a) (hr : a+b ≤ r) :
    around b E y ≤ around r E x := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => he _)
  intro i hi
  exact (h.trans (mem_ball.mp hi)).mono hr

omit [NeZero L] in
theorem near_le (he : ∀ x, 0 ≤ E x) (h : Near x y r) : E y ≤ around r E x :=
  single_le_sum (f := E) (fun _ _ => he _) (mem_ball.mpr h)

omit [NeZero L] in
theorem card_ball (x : Site L) (r : ℕ) : ((ball x r).card:ℝ) ≤ vol r := by
  unfold vol; exact_mod_cast ball_bound x r

theorem sum_around (he : ∀ x, 0 ≤ E x) (r : ℕ) :
    ∑ x, around r E x ≤ vol r * (∑ x, E x) := by
  have hh (x) : around r E x = ∑ y, if y ∈ ball x r then E y else 0 := by
    rw [← sum_filter,show univ.filter (· ∈ ball x r) = ball x r by ext; simp]; rfl
  simp only [hh,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have ht : univ.filter (fun x => i ∈ ball x r) = ball i r := by
    ext j; simp only [mem_filter,mem_univ,true_and,mem_ball]; exact ⟨Near.symm,Near.symm⟩
  rw [← sum_filter,ht,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_ball _ _) (he i)

omit [NeZero L] in
theorem lift_in {c : Point} (h : Near (proj L c) y r) :
    ∃ u, near c u r ∧ proj L u = y := by
  rw [Near,← image_cube,Finset.mem_image] at h
  simpa only [mem_cube] using h

theorem vol_one (r : ℕ) : 1 ≤ vol r := by
  unfold vol; exact one_le_pow₀ (by simp)

theorem path_bound {H : Region} {c u v : Point} {f : Point → ℝ} {b : ℝ}
    (h : Walk (Geometry.side c r H) u v) (hb : 0 ≤ b)
    (he : ∀ i j, near c i r → near c j r → H i → H j → step i j → |f i-f j| ≤ b) :
    |f u-f v| ≤ vol r * b := by
  have hg : Gradient (Geometry.side c r H) f (fun _ => b^2) :=
    ⟨fun i => sq_nonneg _,fun i j hi hj hs => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i j hi.1 hj.1 hi.2 hj.2 hs) _⟩
  have ht := hg.variation (cube c r) (h.mono fun i hi => ⟨mem_cube.mpr hi.1,hi⟩)
  simpa only [sum_const,nsmul_eq_mul,card_real,Real.sqrt_sq hb] using ht

theorem neighbor {u v : Point} (he : step u v) (L : ℕ) :
    Adj (proj L u) (proj L v) := by
  obtain ⟨e,h|h⟩ := (edge_iff _ _).mp (step_project L he)
  · exact .inr ⟨e,.inl ⟨h.1.symm,h.2.symm⟩⟩
  exact .inr ⟨e,.inr ⟨h.1.symm,h.2.symm⟩⟩

omit [NeZero L] in
theorem adj_lift {u : Point} (h : Adj (proj L u) y) :
    y = proj L u ∨ ∃ v, step u v ∧ proj L v = y := by
  rcases h with h|⟨e,⟨hx,hy⟩|⟨hx,hy⟩⟩
  · exact .inl h.symm
  · right
    refine ⟨u+Pi.single e.2 1,⟨e.2,?_,Or.inl ?_⟩,?_⟩
    · intro j hj; simp [Pi.single_eq_of_ne hj]
    · simp
    rw [map_add,← hx,← hy,tip]
    congr 1
    funext j; by_cases hj : j = e.2 <;> simp [proj,hj,unitStep,Pi.single_eq_of_ne]
  · right
    refine ⟨u-Pi.single e.2 1,⟨e.2,?_,Or.inr ?_⟩,?_⟩
    · intro j hj; simp [Pi.single_eq_of_ne hj]
    · simp
    rw [map_sub,← hy,← hx,tip]
    have he : proj L (Pi.single e.2 1) = unitStep L e.2 := by
      funext j; by_cases hj : j = e.2 <;> simp [proj,hj,unitStep,Pi.single_eq_of_ne]
    rw [he,add_sub_cancel_right]

end Dyson.Core.Bridge
