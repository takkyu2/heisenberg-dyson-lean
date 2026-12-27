module
public import Dyson.Stride.Level

@[expose] public section
noncomputable section
namespace Dyson.Stride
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
open Dyson.Reservoir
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
variable {cost₁ cost₂ : ℕ → ℝ} {width width' : ℝ} {τ : Equiv.Perm (Site L)}

def enough (s : ℝ) := 4 ≤ s ∧
  100000*(Bloch.coldHeat+1) ≤ threshold s ∧
  exp (-(threshold s)) * (2*s^5) ≤ 1

theorem eventually_enough : ∀ᶠ s : ℝ in atTop, enough s := by
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).comp rising
  filter_upwards [eventually_ge_atTop (4:ℝ),
    rising.eventually (eventually_ge_atTop (100000*(Bloch.coldHeat+1))),
    h₁.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with s hs hh hu
  refine ⟨hs,hh,?_⟩
  change threshold s^20 * exp (-(threshold s)) ≤ 1/2 at hu
  rw [show (20:ℕ) = 4*5 by rfl,pow_mul,threshold_four (by linarith)] at hu
  linarith

theorem enough.stretch_cost (H : enough s) (g : Grid L s) (hj : 0 < j) :
    (j:ℝ)*stretch g.p (peak (elapsed g (j*g.n))) (threshold s) g.n ≤ 1 := by
  rw [time_half]
  let t := (j:ℝ)*(s/2)
  let K := threshold s
  let a := Bloch.coldHeat+1
  have ha : 1 ≤ a := le_add_of_nonneg_left Bloch.coldHeat_pos.le
  have hk : 100000*a ≤ K := H.2.1
  have hh : 1 ≤ K := by linarith
  have hs : 4 ≤ s := H.1
  have ht : t ≥ s/2 := le_mul_of_one_le_left (by linarith) (by exact_mod_cast hj)
  have hp : 0 < t := by linarith
  have hq : K^2 ≤ 2*√t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,show (2:ℕ)*2=4 from rfl,mul_pow,Real.sq_sqrt hp.le]
    have he : K^4 = s := threshold_four g.time.le
    linarith
  have hm : (rateCap K+K)*a ≤ √t := by
    unfold rateCap
    nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ K by linarith),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ a by linarith)]
  have he : (j:ℝ)*g.n*g.p.d = t := by rw [mul_assoc,g.dur]
  have hjt : (j:ℝ) ≤ t := by unfold t;nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  change (j:ℝ)*stretch g.p (peak t) K g.n ≤ 1
  have hf : 0 ≤ peak t := (positive_peak t hp).le
  calc
    _ = peak t * (rateCap K*t + j*K) := by unfold stretch;linear_combination rateCap K * peak t * he
    _ ≤ peak t * (rateCap K*t + t*K) := by gcongr
    _ ≤ 1 := by
      change a / (t*√t) * _ ≤ _
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hm hp.le]

theorem enough.time (H : enough s) (g : Grid L s) (hn : n ≤ Influx.periods s*g.n) :
    elapsed g n ≤ 2*s^5 := by
  have hs : 1 ≤ s := by linarith [H.1]
  apply le_trans (b:=elapsed g (Influx.periods s*g.n))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) g.p.nn
  rw [time_half]
  have ht : (Influx.periods s:ℝ) ≤ 2*s^4 := by
    unfold Influx.periods
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s^4 by positivity),one_le_pow₀ (n:=4) hs]
  nlinarith [mul_le_mul_of_nonneg_right ht g.time.le,show 0 ≤ s^5 from by positivity]

end Dyson.Stride
