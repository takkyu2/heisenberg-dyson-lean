module
public import Dyson.Core.Mass.Scales

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}
variable {y w v x A B ρ : ℝ}

variable {j : ℕ}

def capacityN (R : ℕ) := (2*R)^3

theorem finite (hr : 0 < R) (hL : R ≤ L) (hz : 1 ≤ z) (hj : 0 < j)
    (ha : 0 < a) (hs : s = ((j:ℝ)+1)*a) (he : 0 ≤ 1/2+m s-u)
    (hy : (1/2+m s-u)^k = y) (hc : 2*cost a (6*capacityN R) z ≤ y/4)
    (hδ : 0 < δ) (hd : δ * capacityN R ≤ markRate R a/2)
    (ht : Layers.radiusTail L s u ≤ Real.exp (-(δ*(L:ℝ)^3*y)))
    (hx : Real.log 2 ≤ δ*(L:ℝ)^3*y/4) (hl : 0 ≤ l) (hl' : l ≤ δ*(L:ℝ)^3*y/4)
    (hm : l*(capacityN R*r:ℝ) ≤ Real.log 2*(L:ℝ)^3) :
    (L:ℝ)^3 * y * tilted L s r l ≤ 16*((k:ℝ)+1) * moment (label hr hL) s r k l := by
  let p := label hr hL
  let q := fun i => δ * Dyson.Core.Symmetric.count p i
  let b := markRate R a
  have hb : 0 < b := floorRate_pos ha _
  have hb1 : b ≤ 1 := by
    refine (floorRate_le a (lengthBound R) 0 (by omega)).trans ?_
    simp [Thinning.coeff]
  have hq (i) : q i ≤ b/2 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (capacity hr hL i)) hδ.le).trans hd
  have h0 (i) : q i / b ≤ 1/2 := (div_le_iff₀ hb).mpr (by linarith [hq i])
  have hs' : a ≤ s := by rw [hs,add_mul,one_mul]; exact le_add_of_nonneg_left (by positivity)
  have hw (J π) : 0 ≤ markedW p k b a s J π :=
    weights_pos (record_good hr hL ha hs' k J) _ _
  have hu := insertion_bound (rect hr hL) (capacity hr hL) hz hj ha.le hs hδ
    (d := q) (fun _ => rfl) (fun i => by linarith [hq i]) he k
  rw [hy] at hu
  have hm' : 2 * cost a (6*capacityN R) z * δ * (L:ℝ)^3 ≤ δ*(L:ℝ)^3*y/4 := by
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ δ*(L:ℝ)^3 by positivity)]
  have hh := transfer hs' ha.le hb hw hδ (q := q) (fun _ => rfl) h0 hl hm
    (capacity hr hL) (thin_bound hu ht hm' hx hl')
  apply le_of_mul_le_mul_left _ hδ
  unfold p at *
  linarith only [hh]

theorem squeeze (hw : 0 < w) (hz : 0 ≤ z) (hv : 0 < v)
    (h : v * (64*((k:ℝ)+1)*w) * z ≤ 16*((k:ℝ)+1)*A)
    (hh : A ≤ v*(z*(a+b+c)+x+y)) (ha : a ≤ w) (hb : b ≤ w) (hc : c ≤ w)
    (hy : y ≤ x) : w*z ≤ 2*x := by
  have he : 4*w*z ≤ z*(a+b+c)+x+y := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*((k:ℝ)+1)*v by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left hh (show 0 ≤ 16*((k:ℝ)+1) by positivity)]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) hz]

end Dyson.Core.Mass
