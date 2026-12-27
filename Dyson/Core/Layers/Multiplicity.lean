module
public import Dyson.Core.Layers.Exclude

@[expose] public section
noncomputable section
namespace Dyson.Core.Layers
open Finset Matrix Squares Dyson.Core.Cross FreeEnergy Windows Angular Quantum Replicas Filter Topology NormedSpace
open scoped Classical

open scoped Kronecker
variable {n : Size} {B W : ℕ} [NeZero B] [NeZero W]
variable {s t h x y a b z m₀ ε η c d κ r : ℝ}
variable {ι : Type} [Fintype ι] {p : ι → Noise}
variable {L : ℕ} [NeZero L] {u v w : ℂ}
open scoped ComplexConjugate
open scoped Matrix.Norms.Operator

def low (L : ℕ) [NeZero L] (s d : ℝ) :=
  ∑ r ∈ radiiSq (Site L),
    if radius r ≤ (m s-d)*(L:ℝ)^3 then spinSquaredLaw L s r else 0

def support (L : ℕ) [NeZero L] (s d : ℝ) :=
  (radiiSq (Site L)).filter fun r =>
    radius r ≤ (m s-d)*(L:ℝ)^3 ∧ joint L s r (radius r) ≠ 0

theorem count_support (L : ℕ) [NeZero L] (s d : ℝ) :
    (support L s d).card ≤ L^3+1 := by
  let spin (i : ℕ) := (i:ℝ)/2*((i:ℝ)/2+1)
  have hs : support L s d ⊆ (range (L^3+1)).image spin := by
    intro r hr
    have hp := (mem_filter.mp hr).2.2
    obtain ⟨_,hu,he,_⟩ := joint_support L s r (radius r) hp
    obtain ⟨i,hi,_⟩ := joint_uniform L s r (radius r) hp
    have hb : (i:ℝ) ≤ (L:ℝ)^3 := by linarith
    have hg : i ≤ L^3 := by exact_mod_cast hb
    refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    unfold spin
    rw [hi]; linarith
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_range _))

theorem low_eq (L : ℕ) [NeZero L] (s d : ℝ) :
    low L s d = ∑ r ∈ support L s d, (2*radius r+1)*joint L s r (radius r) := by
  rw [support,sum_filter,low]
  apply Finset.sum_congr rfl
  intro r _
  rw [sphere_top]
  split_ifs <;> simp_all

theorem low_bound (k : ℕ) (hv : ∀ r, rad (even k) r ≤ m s-d →
      top (even k) s r < Real.exp (-a*side k)) :
    low (side k) s d ≤ ((side k:ℝ)^3+1)^2 * Real.exp (-a*side k) := by
  let V := (side k:ℝ)^3
  have hp := volume_pos (side k)
  let S := support (side k) s d
  have hc : (S.card:ℝ) ≤ V + 1 := by
    unfold V S; exact_mod_cast count_support (side k) s d
  rw [low_eq]
  refine (Finset.sum_le_sum (s := S) (g := fun _ => (V+1)*Real.exp (-a*side k)) ?_).trans ?_
  rotate_left
  · rw [Finset.sum_const,nsmul_eq_mul,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by unfold V; positivity)
  intro r hr
  obtain ⟨hl,hg⟩ := (mem_filter.mp hr).2
  have hb := (joint_support (side k) s r (radius r) hg).2.1
  exact mul_le_mul (by unfold V; linarith) (hv r ((div_le_iff₀ hp).mpr hl)).le
    (joint_nonneg _ _ _ _) (by unfold V; positivity)

theorem absorb_six (ha : 0 < a) (hx : 0 ≤ x) :
    (x^3+1)^2 * Real.exp (-a*x) ≤
      (1+1/(a/12))^6 * Real.exp (-(a/2)*x) := by
  have hh := absorb_volume (show (0:ℝ)<a/12 by positivity) hx
  have hu : x^3+1 ≤ (x+1)^3 := by nlinarith
  have he : (x^3+1)^2 ≤ ((1+1/(a/12))*Real.exp (a/12*x))^6 := by
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
    rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) hh _
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  congr 2; push_cast; ring

end Dyson.Core.Layers
