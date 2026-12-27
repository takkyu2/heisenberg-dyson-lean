module
public import Dyson.Reservoir.Savings

@[expose] public section
noncomputable section
namespace Dyson.Reservoir
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Rotation
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono dampStep)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open Dyson.Thermal (heat spectral)
open Dyson.Flat (P P_pos P_one P_mul P_sub P_zero shade shade_total shade_nn P_lip)
open Dyson.Flood
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y Z : M (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}
variable {O Q : Site L → M (Site L)} {d₁ : Site L → SetL L} {H : ℝ}
variable {b₂ f₀ f₁ : Site L → ℝ} {u₀ u₁ : ℝ}

theorem side_cost (μ : Mesh L) (hb : Range K b₂) (B : SetL L) (c : Tick L) (i : Site L) :
    ∑ j, b₂ j*gate μ B c j i ≤ max (b₂ i) (b₂ (Gas.swap c i)) + 6*μ.d*K := by
  have hk := (hb i).1.trans (hb i).2
  by_cases he : seen B c = none
  · rw [route_act]
    apply add_le_add (le_max_left ..)
    have hv (a : Edge L) : rate μ B c a ≤ μ.d := by
      simp only [rate,he,ite_true];split
      · exact le_rfl
      exact μ.nn
    apply le_trans (b:=∑ a : Edge L, μ.d*(K*ends a i))
    · apply sum_le_sum;intro a _
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (edge_bound hb i a))
        (rate_nn μ B c a)).trans (mul_le_mul_of_nonneg_right (hv a) (mul_nonneg hk (ends_nn ..)))
    rw [← Finset.mul_sum,← Finset.mul_sum,sum_ends];exact le_of_eq (by ring)
  have ht : ∑ j, b₂ j*gate μ B c j i = b₂ (Gas.swap c i) := by
    rw [route_act,← rate_act,gate_eval]
    simp only [repl,ite_eq_right he,Avg.const]
  rw [ht];exact (le_max_right ..).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) μ.nn) hk))

def rateCap (K : ℝ) := 11000+10*K

theorem shift (μ : Mesh L) (hb : Range K b₂) (B : SetL L) (c : Tick L) (i : Site L) :
    ∑ j, b₂ j * gate μ B c j i + (24*μ.d+2*strike c i) ≤
      (rateCap K*μ.d + credit μ K b₂ c i) + leak K b₂ c i := by
  have hk := (hb i).1.trans (hb i).2
  unfold rateCap
  linarith only [side_cost μ hb B c i,credit_step μ hb c i,μ.nn,mul_nonneg hk μ.nn]

def crowded (X : M (Site L)) (H C : ℝ) (b : Site L → ℝ) :=
  ∀ i, traffic X i ≤ H+C*b i

theorem gate_in (μ : Mesh L) (B : SetL L) (c : Tick L) (i : Site L) :
    ∑ j, gate μ B c j i = 1 := by
  simpa only [gate_symm μ B c i] using gate_sum μ B c i

theorem incoming (μ : Mesh L) (B : SetL L) (c : Tick L) (i : Site L)
    (hc : crowded X H C b₂) :
    traffic (X*gate μ B c) i ≤ H+C*∑ j, b₂ j*gate μ B c j i := by
  simp only [traffic,Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul]
  apply le_trans (sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_right (hc j)
    (gate_pos μ B c j i))
  simp only [add_mul,sum_add_distrib,mul_assoc,← Finset.mul_sum,gate_in,mul_one,le_refl]

end Dyson.Reservoir
