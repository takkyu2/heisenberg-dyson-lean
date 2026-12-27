module
public import Dyson.Core.Geometry.Good

/-! Pairing on a finite torus. No boundary condition is imposed on
the distribution. Its mass outside the starting ball is charged once. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Real
attribute [local irreducible] ball

variable {L : ℕ} [NeZero L]

def leak (w : Site L → ℝ) (x : Site L) (r : ℕ) :=
  ∑ y, if y ∈ ball x r then 0 else w y

structure Packet (B : Finset (Site L)) (w : Site L → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i ≤ 1
  open_at : ∀ i, w i ≠ 0 → i ∉ B

variable {c : Point} {B : Finset (Site L)} {r : ℕ} {w f : Site L → ℝ}

theorem Packet.le_one (hw : Packet B w) (i) : w i ≤ 1 :=
  (single_le_sum (fun j _ => hw.pos j) (mem_univ i)).trans hw.mass

theorem Packet.in_cube (hw : Packet B w) (c : Point) (hr : 2*r < L) :
    localSum (w ∘ proj L) r c ≤ 1 := (injective_sum hr hw.pos c).trans hw.mass

theorem Packet.access (hw : Packet B w) (h : Mobile c r B) (i : Point) (hi : i ∈ cube c r)
    (he : (w ∘ proj L) i ≠ 0) : reaches (holes B) 20 i :=
  h _ hi (hw.open_at _ he)

theorem Packet.norm (hw : Packet B w) : l2 univ w ≤ 1 := by
  rw [l2,sqrt_le_left zero_le_one,one_pow]
  exact (sum_le_sum fun i _ => (show w i^2 ≤ w i by rw [sq]; exact mul_le_of_le_one_right (hw.pos i) (hw.le_one i))).trans hw.mass

theorem image_cube (L : ℕ) (c : Point) (r : ℕ) :
    (cube c r).image (proj L) = ball (proj L c) r := by
  rw [← translate_cube c,image_image]
  simp only [Function.comp_def,map_add]
  rw [ball]

theorem local_norm (w : Site L → ℝ) (c : Point) (hr : 2*r < L) :
    l2 (cube c r) (w ∘ proj L) ≤ l2 univ w :=
  sqrt_le_sqrt (injective_sum hr (f := fun i => w i^2) (fun _ => sq_nonneg _) c)

theorem split_pair (hw : Packet B w) (hf : ∀ i, f i ≤ 1) (hr : 2*r < L) (c : Point) :
    w ⬝ᵥ f ≤ paired c r (w ∘ proj L) (f ∘ proj L) + leak w (proj L c) r := by
  have he : paired c r (w ∘ proj L) (f ∘ proj L) =
      ∑ i, if i ∈ ball (proj L c) r then w i*f i else 0 := by
    rw [sum_ite_mem,univ_inter,← image_cube,sum_image (proj_inj hr _)]
    rfl
  rw [he,leak,← sum_add_distrib,dotProduct]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ ball (proj L c) r
  · simp [hi]
  · simpa [hi] using mul_le_of_le_one_right (hw.pos i) (hf i)

theorem Packet.leak_pos (hw : Packet B w) (x : Site L) (r : ℕ) : 0 ≤ leak w x r :=
  sum_nonneg fun i _ => by split; exact le_rfl; exact hw.pos _

end Dyson.Core.Geometry
