module
public import Dyson.Reservoir.Prefix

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

theorem paint_mono (μ : Mesh L) (n : ℕ) (h : ℝ)
    (hfg : ∀ r, r.length = n → F r ≤ G r) :
    paintLaw μ n h F ≤ paintLaw μ n h G := by
  change μ.run n (fun r => Screen.density h r*F r)/total μ n h ≤
    μ.run n (fun r => Screen.density h r*G r)/total μ n h
  apply div_le_div_of_nonneg_right _ (total_pos ..).le
  exact μ.compare _ fun r hr => mul_le_mul_of_nonneg_left (hfg r hr) (Layer.phase_pos ..).le

theorem savings (hμ : Slow μ) (hh : 0 ≤ h) (hK : 0 ≤ K) (hj : j ≤ n) :
    paintLaw μ n h (fun r => money (past μ K j r)) ≤ 2*vol L := by
  induction j with
  | zero =>
    simp only [past,history,List.take_zero,List.foldl_nil,money,Pi.zero_apply,
      exp_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,Avg.const]
    unfold vol;linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Site L))]
  | succ j ih =>
    have he := spent hμ hh hj K
    have hu := paint_mono μ n h (F:=fun r => (1+10000*μ.d)*money (past μ K (j+1) r))
      (G:=fun r => money (past μ K j r) + 10000*μ.d*vol L + 18*purse (past μ K j r) (now j r))
      (fun r hr => by rw [past_step μ K (show j < r.length by omega)]
                      exact next μ (past_range μ hK j r) _)
    simp only [Avg.add,Avg.const,Avg.scale] at hu
    have hd := μ.hd
    have hi := ih (by omega)
    apply le_of_mul_le_mul_left _ (show 0 < 1+10000*μ.d by positivity)
    linarith only [he,hu,hi,mul_le_mul_of_nonneg_left hi μ.nn,
      mul_nonneg μ.nn (vol_pos L).le]

def tollAt (K : ℝ) (b : Site L → ℝ) (c : Tick L) :=
  36*exp (-K)*purse b c

theorem toll_le (K : ℝ) (b : Site L → ℝ) (c : Tick L) :
    ∑ i, leak K b c i ≤ tollAt K b c := by
  simp only [leak,← Finset.mul_sum,tollAt]
  have hp := purse_nn b c
  exact (mul_le_mul_of_nonneg_left (total_strike c) (by positivity)).trans_eq (by ring)

theorem cost_le (hμ : Slow μ) (hh : 0 ≤ h) (hK : 0 ≤ K) (hj : j < n) :
    paintLaw μ n h (fun r => tollAt K (past μ K j r) (now j r)) ≤
      3456*exp (-K)*μ.d*vol L := by
  have hd := μ.hd
  simp only [tollAt,Avg.scale]
  exact (mul_le_mul_of_nonneg_left ((spent hμ hh hj K).trans (mul_le_mul_of_nonneg_left
    (savings hμ hh hK hj.le) (by positivity))) (by positivity)).trans_eq (by ring)

end Dyson.Reservoir
