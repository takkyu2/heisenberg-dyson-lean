module
public import Dyson.Bloch.Slope

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

variable {U : RM (Site L)}

def fibre (B : Finset (Site L)) (i : Site L) :=
  univ.filter (fun j => fill B j = fill B i)

theorem fibre_bound (B : Finset (Site L)) (i : Site L) : ((fibre B i).card:ℝ) ≤ vol 120 := by
  have he : fibre B i ⊆ ball i 120 := by
    intro j hj
    have hh := (mem_filter.mp hj).2
    have ht := fill_near B j
    rw [hh] at ht
    exact (fill_near B i).trans ht.symm
  unfold vol
  exact_mod_cast (card_le_card he).trans (ball_bound _ _)

theorem collision {α : Type} [Fintype α] [DecidableEq α] {F : RM α}
    (h : Ortho F) (p : α → α) (g : α → ℝ) :
    ∑ i, (∑ x, g x * F i (p x))^2 =
      ∑ x, ∑ y, if p y = p x then g x*g y else 0 := by
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = (g x*g y) * ∑ i, F i (p y) * F i (p x) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [h.cols]

theorem Ortho.repeat_bound (h : Ortho U) (B : Finset (Site L)) (g : Site L → ℝ) :
    ∑ i, (∑ x, g x * raised B (U i) x)^2 ≤ vol 120 * ∑ x, g x ^ 2 := by
  change (∑ i, (∑ x, g x * U i (fill B x))^2) ≤ _
  rw [collision h]
  let H (x y) := if fill B y = fill B x then (g x)^2 else 0
  have he : ∑ x, ∑ y, H x y ≤ vol 120 * ∑ x, g x ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [show ∑ y, H x y = ∑ _ ∈ fibre B x, g x ^ 2 by rw [fibre,sum_filter],
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (fibre_bound B x) (sq_nonneg _)
  have ht : ∑ x, ∑ y, H y x ≤ vol 120 * ∑ x, g x ^ 2 := by rw [sum_comm]; exact he
  have hu := add_le_add he ht
  rw [← sum_add_distrib] at hu
  have hb (x y) : 2*(if fill B y = fill B x then g x*g y else 0) ≤ H x y + H y x := by
    by_cases he : fill B y = fill B x
    · simp only [H,he,↓reduceIte]; nlinarith [sq_nonneg (g x-g y)]
    · simp [H,he,Ne.symm he]
  apply le_of_mul_le_mul_left _ two_pos
  rw [two_mul (vol 120*_)]
  refine le_trans ?_ hu
  simp only [Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => hb _ _

theorem collision_count (B : Finset (Site L)) :
    (∑ x, ((fibre B x).card:ℝ)) ≤ (L:ℝ)^3 + 2 * vol 120 * B.card := by
  let H (x y) : ℝ := if x ∈ B ∧ fill B y = fill B x then 1 else 0
  have he : ∑ x, ∑ y, H x y ≤ vol 120 * B.card := by
    have hf (x) : ∑ y, H x y = if x ∈ B then ((fibre B x).card:ℝ) else 0 := by
      by_cases hx : x ∈ B <;> simp [H,hx,fibre]
    simp only [hf,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter]
    exact (sum_le_card_nsmul _ _ _ (fun i _ => fibre_bound B i)).trans_eq
      (by rw [nsmul_eq_mul,mul_comm])
  have ht : ∑ x, ∑ y, H y x ≤ vol 120 * B.card := by rw [sum_comm]; exact he
  have hs : ∑ x : Site L, ∑ y, (if y = x then (1:ℝ) else 0) = (L:ℝ)^3 := by simp
  have hu := add_le_add (add_le_add hs.le he) ht
  apply le_trans _ (hu.trans_eq (by ring))
  simp only [fibre,← sum_boole,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hf : fill B y = fill B x
  · by_cases hx : x ∈ B
    · simp [H,hf,hx]; split_ifs <;> norm_num
    by_cases hy : y ∈ B
    · simp [H,hf,hx,hy]; split <;> norm_num
    rw [fill_self hx,fill_self hy] at hf
    simp [H,hf,hx]
  · simp [H,hf,Ne.symm hf]; split <;> norm_num

end Dyson.Bloch
