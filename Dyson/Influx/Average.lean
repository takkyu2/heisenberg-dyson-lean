module
public import Dyson.Influx.Sum

@[expose] public section
noncomputable section
namespace Dyson.Influx
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Thermal (heat spectral gap returnSum bondSum)
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}

theorem step_price (g : Grid L s) (hr : 1 ≤ ρ) (i : Site L) :
    |g.p.run g.n (fun r => heat (ρ*s-s/2) (disp r i)) - heat (ρ*s) 0| ≤ 72*s*g.p.d := by
  have hu := Integrates.run g.p g.n (fun r k => mode (disp r i) k)
    (fun r => heat (ρ*s-s/2) (disp r i)) (fun r => Integrates.mode_heat s ρ (disp r i))
  rw [← hu.2]
  simp only [Mesh.disp_average,Collision.charge,heat,Cubic.fourier,mode_zero,one_mul]
  rw [← mean_sub (by fun_prop) (by fun_prop)]
  apply le_trans _ (mean_const (72*s*g.p.d)).le
  apply mean_abs (intCube (by fun_prop)) (intCube (by fun_prop))
  refine Eventually.of_forall fun k => ?_
  have he : spectral (ρ*s) k = spectral (ρ*s-s/2) k * spectral (g.n*g.p.d) k := by
    rw [← spec_add,g.dur,sub_add_cancel]
  rw [he,← mul_sub,abs_mul,abs_of_nonneg (spec_nn _ _)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (spec_le (by nlinarith [g.time]) k))
  exact (euler g.p.hd.le g.p.hs g.n k).trans (le_of_eq (by
    linear_combination 144*g.p.d*g.dur))

theorem reference_error (g : Grid L s) (hz : z ∈ Set.Icc (0:ℝ) 1) (J : ℕ) :
    |prior g (plain (reference s z J)) - returns s z J| ≤ J*(72*s*g.p.d) := by
  change |pick L (fun i => g.p.run g.n (fun r => reference s z J i r)) - _| ≤ _
  rw [← (pick L).const (returns ..),← Avg.sub]
  apply (Avg.abs_le ..).trans
  apply Avg.le;intro i
  simp only [reference,returns,Avg.sum,Avg.scale,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _j ∈ range J, 72*s*g.p.d) _ (by simp)
  apply sum_le_sum;intro j _
  rw [abs_mul,abs_of_nonneg (pow_nonneg hz.1 _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)).trans
    (step_price g (by simp) i)

theorem reference_limit (L : ℕ) [NeZero L] (s : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (J : ℕ) :
    Tendsto (fun g : Grid L s => prior g (plain (reference s z J))) (fine L s)
      (𝓝 (returns s z J)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun g => reference_error g hz J)
    (by simpa using ((Grid.vanishes L s).const_mul (72*s)).const_mul (J:ℝ))

theorem energy_average (g : Grid L s) (z : ℝ) (J : ℕ) :
    prior g (fun a => restEnergy g.p g.n a.2 a.1 * plain (reference s z J) a) =
      money g.p g.n s z J := by
  change pick L (fun i => g.p.run g.n (fun r => restEnergy g.p g.n r i *
    reference s z J i r)) = _
  simp only [reference,mul_sum,mul_left_comm (restEnergy ..) (z^_),Avg.sum,Avg.scale]
  simp only [money,tagged,pick_eq]

end Dyson.Influx
