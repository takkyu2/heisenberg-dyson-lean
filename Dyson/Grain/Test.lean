module
public import Dyson.Grain.Metric

@[expose] public section
noncomputable section
namespace Dyson.Grain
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
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}

def constant (K : ℝ) := 48*price K
def grade (K t : ℝ) := constant K / (1+t)^2

theorem constant_pos (hk : 0 ≤ K) : 0 < constant K := mul_pos (by norm_num) (price_pos hk)
theorem grade_pos (hk : 0 ≤ K) (ht : 0 ≤ t) : 0 < grade K t :=
  div_pos (constant_pos hk) (by positivity)
theorem grade_mono (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t) : grade K t ≤ grade K s := by
  have := constant_pos hk;unfold grade;gcongr

theorem derivative (h : Regular μ B r K) (i : Site L) :
    Lip (P μ r.length i) (grade K (duration μ r)) := by
  intro x v hv
  obtain ⟨a,b,rfl,ha,hb⟩ := Land.half μ r
  let t := duration μ (a++b)
  have ht : 0 ≤ t := duration_nn ..
  rw [Flat.symmetry,Flat.symmetry μ _ i x,List.length_append,← P_mul,
    Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hp := price_pos h.nn
  have hh := shape_pos (duration_nn μ b)
  apply le_trans (b:=(∑ j, |P μ a.length (x+reduce L v) j - P μ a.length x j|)*
    (price K * shape (duration μ b)))
  · rw [Finset.sum_mul]
    apply sum_le_sum; intro j _
    rw [← sub_mul,abs_mul,abs_of_nonneg (P_pos ..)]
    exact mul_le_mul_of_nonneg_left (free_upper h.right j i) (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_right (P_lip μ _ x hv) (mul_nonneg hp.le hh.le)).trans
  have hu : shade μ a.length ≤ 6*slope t := by
    have he := (Channel.halve ht (duration_nn μ a) ha).2
    unfold shade;unfold Cuts.slope duration at he
    unfold Cuts.slope
    simp only [div_eq_mul_inv] at he ⊢;linarith only [he]
  apply (mul_le_mul hu (mul_le_mul_of_nonneg_left (Channel.halve ht (duration_nn μ b) hb).1 hp.le)
    (mul_nonneg hp.le hh.le) (mul_nonneg (by norm_num) (Cuts.slope_pos ht).le)).trans
  change _ ≤ grade K t
  apply le_of_eq
  have he : slope t * shape t = 1 / (1+t)^2 := by
    rw [Cuts.slope,shape,one_div,one_div,← mul_inv,← pow_succ',show (3+1:ℕ)=2*2 by rfl,
      pow_mul,sq_sqrt (by positivity),one_div]
  unfold grade constant
  linear_combination 48*price K*he

theorem expectation (μ : Mesh L) (h : Lip f C) (i : Site L) (m : ℕ) (hc : 0 ≤ C) :
    |(P μ m *ᵥ f) i - f i| ≤ 9*√(1+m*μ.d)*C := by
  rw [mulVec,dotProduct,Flat.act,Flat.stroll]
  apply le_trans (b:=μ.run m (fun r => rad (disp r i)*C))
  · have hh := (μ.run m).difference (fun r => f (dest r i)) (fun _ => f i)
    rw [Avg.const] at hh
    apply hh.trans
    apply Avg.mono;intro r
    simpa only [landing μ.wide] using h.global i (disp r i)
  rw [Avg.mul];exact mul_le_mul_of_nonneg_right (mean_rad ..) hc

theorem change_time (h : Regular μ B r K) (i x : Site L) (m : ℕ) :
    |P μ (r.length+m) i x - P μ r.length i x| ≤
      9*√(1+m*μ.d)*grade K (duration μ r) := by
  have he : P μ (r.length+m) i x = (P μ m *ᵥ P μ r.length i) x := by
    rw [← P_mul,Matrix.mul_apply,mulVec,dotProduct]
    apply sum_congr rfl; intro j _
    rw [Flat.symmetry μ m j x,mul_comm]
  rw [he]
  exact expectation μ (derivative h i) x m (grade_pos h.nn (duration_nn ..)).le

theorem variation (h : Regular μ B r K) (i x : Site L)
    (he : Envelope μ x w K) :
    |P μ (r++w).length i (dest w x) - P μ r.length i x| ≤
      (9+K)*√(1+duration μ w)*grade K (duration μ r) := by
  rw [List.length_append]
  have hh := (derivative h i).global x (disp w x)
  rw [landing μ.wide] at hh
  apply (abs_sub_le ..).trans ((add_le_add (change_time h i (dest w x) w.length)
    (hh.trans (mul_le_mul_of_nonneg_right he.full (grade_pos h.nn (duration_nn ..)).le))).trans_eq ?_)
  unfold duration;ring

end Dyson.Grain
