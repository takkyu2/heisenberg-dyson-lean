module
public import Dyson.Land.Useful

@[expose] public section
noncomputable section
namespace Dyson.Land
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}

def shape (t : ℝ) := 1/(√(1+t))^3
def price (K : ℝ) := base * (2*(unitTime+K))^3

theorem shape_pos (ht : 0 ≤ t) : 0 < shape t := by unfold shape;positivity

theorem shape_mono (hs : 0 ≤ s) (ht : s ≤ t) : shape t ≤ shape s := by
  unfold shape; gcongr

theorem shape_eq (ht : 0 ≤ t) : shape t = 1 / ((1+t)*√(1+t)) := by
  rw [shape,pow_succ,sq_sqrt (by positivity)]

theorem price_pos (hk : 0 ≤ K) : 0 < price K := by
  have := base_pos;have := unit_pos;unfold price;positivity

theorem scaled (ht : 0 ≤ t) (_hs : 0 ≤ s) (hk : 0 ≤ K) (he : 1+s ≤ 2*(1+t+K)) :
    √(1+s) ≤ 2*(unitTime+K) * lengthAt t := by
  have hp := lengthAt_ge ht
  have hy := unit_ge
  have hb : 0 ≤ 2*(unitTime+K)*lengthAt t := by nlinarith
  rw [sqrt_le_left hb,mul_pow,lengthAt_sq ht]
  have hd : 0 ≤ t/unitTime := div_nonneg ht unit_pos.le
  have h : 2*(unitTime+K) ≤ (2*(unitTime+K))^2 := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right h (show 0 ≤ 1+t/unitTime by positivity))
  have hu := mul_div_cancel₀ t unit_pos.ne'
  nlinarith only [he,hy,hu,mul_nonneg hk hd]

theorem scaled_row (hm : Rotation.Slow μ) (hw : Wide μ r) (hi : i ∉ B)
    (hs : 0 ≤ s) (hk : waste μ B r ≤ K) (hl : 1+s ≤ 2*(1+duration μ r)) :
    norm2 (course μ B r i) ≤ price K * shape s := by
  have hu := useful_nn μ B r
  have he := scaled hu hs ((waste_nn ..).trans hk) (by unfold waste at hk;linarith only [hk,hl])
  rw [shape,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) he 3)
    (Pass.norm2_pos _)).trans
  rw [mul_pow,mul_left_comm,mul_comm ( (2*(unitTime+K))^3 ),price]
  have := (waste_nn ..).trans hk
  exact mul_le_mul_of_nonneg_right (row_bound hm hw hi) (by have := unit_pos; positivity)

theorem half (μ : Mesh L) (r : Story L) :
    ∃ a b, r = a++b ∧ 1+duration μ r ≤ 2*(1+duration μ a) ∧
      1+duration μ r ≤ 2*(1+duration μ b) := by
  refine ⟨r.take (r.length/2),r.drop (r.length/2),(List.take_append_drop ..).symm,?_⟩
  have he (n : ℕ) (h : r.length ≤ 2*n+1) :
      1+r.length*μ.d ≤ 2*(1+n*μ.d) := by
    have hh : (r.length:ℝ) ≤ 2*n+1 := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hh μ.nn,μ.dt]
  rw [duration,duration,duration,List.length_take,List.length_drop]
  exact ⟨he _ (by omega),he _ (by omega)⟩

theorem upper (hm : Rotation.Slow μ) (hw : Wide μ r) (hi : i ∉ B)
    (hk : waste μ B r ≤ K) (y : Site L) :
    course μ B r i y ≤ price K * shape (duration μ r) := by
  by_cases hy : y ∈ travel B r
  · rw [exits μ _ hi hy]
    exact mul_nonneg (price_pos ((waste_nn ..).trans hk)).le (shape_pos (duration_nn ..)).le
  obtain ⟨a,b,rfl,ha,hb⟩ := half μ r
  rw [waste_join] at hk
  rw [travel_join] at hy
  have h1 := scaled_row hm hw.left hi (duration_nn μ (a++b))
    (le_trans (le_add_of_nonneg_right (waste_nn ..)) hk) ha
  have h2 := scaled_row hm hw.right.reverse hy (duration_nn μ (a++b)) (K:=K)
    (by rw [waste_reverse];exact le_trans (le_add_of_nonneg_left (waste_nn ..)) hk)
    (by rwa [duration_reverse])
  rw [backwards] at h2
  rw [Flood.join,Matrix.mul_apply]
  let f := course μ B a i
  let g := (course μ (travel B a) b)ᵀ y
  have he : 2*∑ x, f x*g x ≤ norm2 f + norm2 g := by
    rw [Pass.norm2,Pass.norm2,dotProduct,dotProduct,← sum_add_distrib,Finset.mul_sum]
    exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (f i-g i)]
  change ∑ x, f x * g x ≤ _
  change norm2 f ≤ _ at h1
  change norm2 g ≤ _ at h2
  linarith only [he,h1,h2]

end Dyson.Land
