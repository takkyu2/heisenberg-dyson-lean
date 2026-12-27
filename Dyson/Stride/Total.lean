module
public import Dyson.Stride.Under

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

theorem average_waste (g : Grid L s) (hh : 0 ≤ h) (j : ℕ) :
    sample g hh (fun a => waste g j a.2 a.1) = miss g hh j / vol L := by
  rw [open_sample,pick_eq,← Avg.sum];rfl

theorem total_loss (g : Grid L s) (hh : 0 < h) (hs : 2 ≤ s) (J : ℕ) :
    shortfall g hh.le (Influx.reference s (exp (-h)) J) ≤
      Influx.capacity s * load g.p (g.n+g.n) hh.le +
      ∑ j ∈ range J, (miss g hh.le j / vol L + eulerFee g j) := by
  have hz : exp (-h) ∈ Set.Ico (0:ℝ) 1 := ⟨(exp_pos _).le,exp_lt_one_iff.mpr (by linarith)⟩
  apply le_trans (b:=sample g hh.le fun a => Influx.capacity s * Information.mark a +
    ∑ j ∈ range J, (waste g j a.2 a.1 + eulerFee g j))
  · rw [shortfall,open_sample,open_sample];apply Avg.mono
    intro x
    apply play_mono;intro r hr B hb
    exact under (g₀:=g) (a₀:=(r,B)) ⟨hr,hb⟩ hs hz J x
  simp only [Avg.add,Avg.scale,load_eq,Avg.sum,Avg.const,average_waste,le_refl]

theorem miss_estimate {g₀ : Grid L s} (H : Law g₀ hh ρ K J) (hj : j < J) :
    miss g₀ hh j / vol L ≤ scale * ρ / (((j:ℝ)+1)*s) := by
  have he : miss g₀ hh j ≤ scale*vol L*ρ/(((j:ℝ)+1)*s) := by
    by_cases hn : j = 0
    · subst j;simpa using H.miss_zero hj
    exact H.miss_pos hj (Nat.pos_of_ne_zero hn)
  apply (div_le_div_of_nonneg_right he (vol_pos L).le).trans_eq
  have hs := g₀.time
  have hv := vol_pos L
  field_simp

def rich := Thermal.zeta (17/16)
theorem rich_pos : 0 < rich := Thermal.zeta_pos (by norm_num)

theorem harmonic (hs : 1 ≤ s) :
    ∑ j ∈ range (Influx.periods s), 1/((j:ℝ)+1) ≤ 2*s^(1/4:ℝ)*rich := by
  have hp : 0 < s := by linarith
  have hr := Thermal.powers_summable (by norm_num : (1:ℝ)<17/16)
  rw [rich,Thermal.zeta_tsum (by norm_num)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hr.sum_le_tsum (range (Influx.periods s)) (fun _ _ => by positivity)) (by positivity))
  rw [Finset.mul_sum];apply sum_le_sum;intro j hj
  have he : (j:ℝ)+1 ≤ 2*s^4 := by
    have ht : (j:ℝ)+1 ≤ Influx.periods s := by exact_mod_cast (mem_range.mp hj : j+1 ≤ _)
    unfold Influx.periods at ht
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s^4 by positivity),one_le_pow₀ (n:=4) hs]
  have h₁ : ((j:ℝ)+1)^(1/16:ℝ) ≤ 2*s^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ)≤1/16)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hp.le,
      show (↑(4:ℕ):ℝ)*(1/16)=1/4 by norm_num]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/16 ≤ 1)).trans_eq (Real.rpow_one _))
      (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [show (17/16:ℝ)=1+1/16 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  exact le_of_eq (by field_simp)

end Dyson.Stride
