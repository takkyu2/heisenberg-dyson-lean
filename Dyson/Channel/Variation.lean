module
public import Dyson.Channel.Action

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

def transition (μ : Mesh L) (B : Finset (Site L)) (i j : Site L) (a b : Story L) :=
  (course μ B a * P μ b.length) i j

theorem compare_tick (μ : Mesh L) (B : Finset (Site L)) (i : Site L) (a b : Story L)
    (c : Tick L) :
    ∑ j, |transition μ B i j (a++[c]) b - transition μ B i j a (c::b)| ≤
    (course μ B a *ᵥ source μ (travel B a) c) i * (3*slope (duration μ b)) := by
  let D := travel B a
  let R := gate μ D c * P μ b.length
  let T := gate μ ∅ c * P μ b.length
  have ht (j : Site L) : transition μ B i j (a++[c]) b - transition μ B i j a (c::b) =
      ∑ x, course μ B a i x * (R x j - T x j) := by
    simp only [transition,Flood.join,one_course,Matrix.mul_assoc,List.length_cons,
      D,R,T,empty_gate,P_mul,show 1+b.length=b.length+1 by omega,mul_sub,sum_sub_distrib]
    simp only [Matrix.mul_apply]
  have hh (x : Site L) : (∑ j, |R x j - T x j|) ≤ source μ D c x * (3*slope (duration μ b)) := by
    apply (row_transition μ D ∅ c b.length x).trans
    unfold source
    simp only [empty_rate,Finset.sum_mul]
    apply sum_le_sum;intro e _
    unfold shade Cuts.slope duration
    apply le_of_eq;ring
  apply le_trans (b:=∑ j, ∑ x, course μ B a i x * |R x j - T x j|)
  · apply sum_le_sum;intro j _;rw [ht]
    simpa only [abs_mul,abs_of_nonneg (course_pos ..)] using
      abs_sum_le_sum_abs (fun x => course μ B a i x * (R x j-T x j)) univ
  rw [sum_comm,mulVec,dotProduct,Finset.sum_mul]
  apply sum_le_sum;intro x _
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh x) (course_pos ..)

def distance (K : ℝ) := 240*price K*K

theorem distance_nn (hk : 0 ≤ K) : 0 ≤ distance K :=
  mul_nonneg (mul_nonneg (by norm_num) (price_pos hk).le) hk

theorem variation (h : Regular μ B r K) (hi : i ∉ B) :
    ∑ j, |course μ B r i j - P μ r.length i j| ≤ distance K * slope (duration μ r) := by
  let G (j : Site L) (a : Story L) c b :=
    |transition μ B i j (a++[c]) b - transition μ B i j a (c::b)|
  have he (j : Site L) : |course μ B r i j - P μ r.length i j| ≤ cuts r (G j) := by
    let T := transition μ B i j
    have hh := Cuts.telescope r T
    have hx : T r [] = course μ B r i j := by simp [T,transition,P_zero]
    have hy : T [] r = P μ r.length i j := by simp [T,transition]
    rw [← hx,← hy,← hh]
    exact Cuts.bound (fun _ _ _ _ => le_rfl)
  apply le_trans (sum_le_sum (fun j _ => he j))
  rw [← Cuts.sum_over]
  apply le_trans (b:=6*price K * cuts r
    (fun a c b => Flood.base μ (travel B a) c * shape (duration μ a)*slope (duration μ b)))
  · rw [← Cuts.scale]
    apply Cuts.mono;intro a c b ht
    have hu := h;rw [ht] at hu
    apply (compare_tick μ B i a b c).trans
    exact (mul_le_mul_of_nonneg_right (source_at hu.left hi c)
      (mul_nonneg (by norm_num) (Cuts.slope_pos (duration_nn ..)).le)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h.convolution (mul_nonneg
    (by norm_num) (price_pos h.nn).le)).trans_eq (by unfold distance;ring)

theorem column (h : Regular μ B r K) (hi : i ∉ travel B r) :
    ∑ j, |course μ B r j i - P μ r.length j i| ≤ distance K * slope (duration μ r) := by
  have ht := variation h.rev hi
  rw [duration_reverse,backwards,List.length_reverse] at ht
  simpa only [transpose_apply,Flat.symmetry μ r.length i] using ht

end Dyson.Channel
