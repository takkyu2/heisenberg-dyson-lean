module
public import Dyson.Cuts.Light
public import Dyson.Reservoir.Credit

@[expose] public section
noncomputable section
namespace Dyson.Cuts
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
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}

theorem exp_strike (μ : Mesh L) (x : Site L) :
    μ.atom (fun c => exp (strike c x)-1) ≤ 54*μ.d := by
  have he (a : Edge L) : exp (ends a x) - 1 ≤ 9*ends a x := by
    have h := (exp_le_exp.mpr (show (1:ℝ) ≤ 2 by norm_num)).trans Reservoir.e2
    unfold ends;rw [Flat.one_zero,Flat.one_zero]
    split_ifs <;> norm_num <;> linarith only [h,Reservoir.e2]
  have ht := sum_le_sum (s:=univ) fun a _ => he a
  rw [← Finset.mul_sum,sum_ends] at ht
  rw [Mesh.expand]
  simp only [strike_none,strike_some,exp_zero,sub_self,sub_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_left ht μ.nn]

def peak (μ : Mesh L) : Site L → Story L → ℝ
  | _,[] => 1
  | x,c::r => (1-exp (-(54*μ.d))) +
    exp (-(54*μ.d))*exp (strike c x)*peak μ (swap c x) r

def score (μ : Mesh L) : Site L → Story L → ℝ
  | _,[] => 1
  | x,c::r => score μ (swap c x) r + (exp (strike c x)-1)*peak μ (swap c x) r

theorem peak_ge (μ : Mesh L) (x : Site L) (r : Story L) : 1 ≤ peak μ x r := by
  induction r generalizing x with
  | nil => exact le_rfl
  | cons c r ih =>
    rw [peak]
    have hp := one_le_exp_iff.mpr (strike_nn c x)
    linarith only [le_mul_of_one_le_right (exp_pos (-(54*μ.d))).le hp,
      le_mul_of_one_le_right (show 0 ≤ exp (-(54*μ.d))*exp (strike c x) by positivity)
        (ih (swap c x))]

theorem peak_le (μ : Mesh L) (x : Site L) (r : Story L) : peak μ x r ≤ score μ x r := by
  induction r generalizing x with
  | nil => exact le_rfl
  | cons c r ih =>
    rw [peak,score]
    have ha : exp (-(54*μ.d)) ≤ 1 := exp_le_one_iff.mpr (by have := μ.hd;linarith)
    have hb := one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (strike_nn c x))
      (peak_ge μ (swap c x) r)
    linarith only [ih (swap c x),mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem peek (μ : Mesh L) (x : Site L) (r w : Story L) :
    exp (jumps x r-54*duration μ r) ≤ peak μ x (r++w) := by
  induction r generalizing x with
  | nil => simpa using peak_ge μ x w
  | cons c r ih =>
    rw [List.cons_append,peak,jumps_cons,
      show duration μ (c::r) = μ.d + duration μ r from (duration_join μ [c] r).trans
        (by rw [duration_tick])]
    apply le_add_of_nonneg_of_le
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by have := μ.hd;linarith)))
    rw [show strike c x+jumps (swap c x) r-54*(μ.d+duration μ r) =
      -(54*μ.d)+strike c x+(jumps (swap c x) r-54*duration μ r) by ring,exp_add,exp_add]
    exact mul_le_mul_of_nonneg_left (ih _) (by positivity)

theorem skipped (μ : Mesh L) (x : Site L) (r w : Story L) :
    score μ (dest r x) w ≤ score μ x (r++w) := by
  induction r generalizing x with
  | nil => simp [dest]
  | cons c r ih =>
    rw [dest,Equiv.Perm.mul_apply,List.cons_append,score]
    exact (ih _).trans (le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr (one_le_exp_iff.mpr (strike_nn c x)))
      (zero_le_one.trans (peak_ge ..))))

theorem covers (hk : 54 ≤ K) (h : ¬ Light μ x r K) : exp K ≤ score μ x r := by
  unfold Light at h
  push Not at h
  obtain ⟨a,u,b,rfl,hh⟩ := h
  rw [List.append_assoc]
  apply le_trans _ (skipped μ x a (u++b))
  apply le_trans _ (peak_le ..)
  apply le_trans _ (peek μ (dest a x) u b)
  rw [exp_le_exp]
  linarith only [hh,mul_le_mul_of_nonneg_right hk (duration_nn μ u)]

end Dyson.Cuts
