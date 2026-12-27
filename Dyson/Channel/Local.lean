module
public import Dyson.Channel.Variation

@[expose] public section
noncomputable section
namespace Dyson.Channel
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}

theorem halve (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 1+s ≤ 2*(1+t)) :
    shape t ≤ 8*shape s ∧ slope t ≤ 2*slope s := by
  have ha : √(1+s) ≤ 2*√(1+t) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)];linarith
  unfold shape Cuts.slope
  constructor
  · field_simp
    linarith only [pow_le_pow_left₀ (sqrt_nonneg _) ha 3]
  field_simp;linarith only [ha]

theorem column_cap (h : Regular μ B r K) (hi : i ∉ travel B r) (j : Site L) :
    course μ B r j i ≤ price K * shape (duration μ r) := by
  simpa only [backwards,transpose_apply,duration_reverse] using h.rev.upper hi j

def precision (K : ℝ) := 32*price K*distance K

theorem precision_nn (hk : 0 ≤ K) : 0 ≤ precision K :=
  mul_nonneg (mul_nonneg (by norm_num) (price_pos hk).le) (distance_nn hk)

theorem cross_term (h : Regular μ B r K) (hi : i ∉ B)
    (hy : y ∉ travel (travel B r) w) (g : Regular μ (travel B r) w K) :
    |course μ B (r++w) i y - P μ (r++w).length i y| ≤
      (distance K * slope (duration μ r)) * (price K * shape (duration μ w)) +
      (price K * shape (duration μ r)) * (distance K * slope (duration μ w)) := by
  let A := course μ B r
  let D := course μ (travel B r) w
  let X := P μ r.length
  let Y := P μ w.length
  have he (j : Site L) :
      |A i j * D j y - X i j * Y j y| ≤
      |A i j-X i j| * (price K * shape (duration μ w)) +
      (price K * shape (duration μ r)) * |D j y-Y j y| := by
    rw [show A i j * D j y - X i j * Y j y =
      (A i j-X i j)*D j y + X i j*(D j y-Y j y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ D j y from course_pos ..),
      abs_of_nonneg (show 0 ≤ X i j from P_pos ..)]
    exact add_le_add (mul_le_mul_of_nonneg_left (column_cap g hy _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (free_upper h i _) (abs_nonneg _))
  rw [Flood.join,List.length_append,← P_mul,Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => he i)).trans
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (variation h hi)
    (mul_nonneg (price_pos h.nn).le (shape_pos (duration_nn ..)).le))
    (mul_le_mul_of_nonneg_left (column g hy)
    (mul_nonneg (price_pos h.nn).le (shape_pos (duration_nn ..)).le))

theorem pointwise (h : Regular μ B r K) (hi : i ∉ B) (hy : y ∉ travel B r) :
    |course μ B r i y - P μ r.length i y| ≤ precision K / (1+duration μ r)^2 := by
  obtain ⟨a,b,rfl,ha,hb⟩ := Land.half μ r
  rw [travel_join] at hy
  apply (cross_term h.left hi hy h.right).trans
  let t := duration μ (a++b)
  have ht : 0 ≤ t := duration_nn ..
  have ⟨ha₁,ha₂⟩ := halve ht (duration_nn μ a) ha
  have ⟨hb₁,hb₂⟩ := halve ht (duration_nn μ b) hb
  have hp := price_pos h.nn
  have hd := distance_nn h.nn
  apply le_trans (b:=(distance K * (2*slope t)) * (price K * (8*shape t)) +
      (price K * (8*shape t)) * (distance K * (2*slope t)))
  · have := shape_pos (duration_nn μ a)
    have := shape_pos (duration_nn μ b)
    have := Cuts.slope_pos (duration_nn μ b)
    have := Cuts.slope_pos ht
    have := shape_pos ht
    gcongr
  have he : slope t * shape t = 1 / (1+t)^2 := by
    rw [Cuts.slope,shape,one_div,one_div,← mul_inv,← pow_succ',show (3+1:ℕ)=2*2 by rfl,
      pow_mul,sq_sqrt (by positivity),one_div]
  change _ ≤ precision K / (1+t)^2
  unfold precision
  apply le_of_eq
  linear_combination (32*price K*distance K)*he

end Dyson.Channel
