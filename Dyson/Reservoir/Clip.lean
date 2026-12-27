module
public import Dyson.Reservoir.Carry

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

def factor (u v : ℝ) := if u ≤ v then 1 else v/u

def thin (X : M (Site L)) (f : Site L → ℝ) : M (Site L) :=
  of fun x i => X x i * factor (traffic X i) (f i)

theorem factor_le (u : ℝ) (hv : 0 ≤ u₁) : factor u u₁ ∈ Set.Icc (0:ℝ) 1 := by
  unfold factor;split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have hp : 0 < u := hv.trans_lt (lt_of_not_ge h)
    exact ⟨by positivity,(div_le_one hp).mpr (le_of_not_ge h)⟩

theorem clamp (hx : cap X C) (hf : ∀ i, 0 ≤ f i) :
    cap (thin X f) C ∧ ∀ i, traffic (thin X f) i ≤ f i := by
  constructor
  · intro x i
    have hh := factor_le (traffic X i) (hf i)
    exact ⟨mul_nonneg (hx x i).1 hh.1,
      (mul_le_of_le_one_right (hx x i).1 hh.2).trans (hx x i).2⟩
  intro i
  change ∑ x, X x i*factor (traffic X i) (f i) ≤ _
  rw [← Finset.sum_mul]
  change traffic X i * factor (traffic X i) (f i) ≤ _
  unfold factor;split
  · simpa using (by assumption : traffic X i ≤ f i)
  next h => rw [mul_div_cancel₀ _ ((hf i).trans_lt (lt_of_not_ge h)).ne']

theorem clamp_loss (hx : cap X C) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (ht : ∀ i, traffic X i ≤ f i + g i) :
    Flood.loss X (thin X f) ≤ ∑ i, g i := by
  rw [Flood.loss,sum_comm]
  apply sum_le_sum;intro i _
  let v := factor (traffic X i) (f i)
  have he (x : Site L) : |X x i-thin X f x i| = X x i*(1-v) := by
    rw [thin,Matrix.of_apply,abs_of_nonneg
      (sub_nonneg.mpr (mul_le_of_le_one_right (hx x i).1 (factor_le _ (hf i)).2)),mul_sub,mul_one]
  simp_rw [he]
  rw [← Finset.sum_mul]
  change traffic X i * (1-factor (traffic X i) (f i)) ≤ _
  rw [mul_sub,mul_one,factor]
  split
  · simpa using hg i
  next h => rw [mul_div_cancel₀ _ ((hf i).trans_lt (lt_of_not_ge h)).ne'];linarith [ht i]

theorem cap_gate (μ : Mesh L) (c : Tick L) (ds : Site L → SetL L) (hx : cap X C) :
    cap (sail X (pulse μ ds c)) C := by
  intro x i
  rw [sail_app];unfold Flood.pulse
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hx x j).1 (gate_pos ..),?_⟩
  apply le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hx x j).2
    (gate_pos μ (ds x) c j i))
  rw [← Finset.mul_sum,gate_in,mul_one]

end Dyson.Reservoir
