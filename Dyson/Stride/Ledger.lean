module
public import Dyson.Stride.Average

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

def sumFuel (μ : Mesh L) (ρ K : ℝ) (n m : ℕ) :=
  ∑ j ∈ range n, fuel μ ρ K (j+m)

theorem add_fuel (μ : Mesh L) (ρ K : ℝ) (n N m : ℕ) :
    sumFuel μ ρ K n (N+m) + sumFuel μ ρ K N m = sumFuel μ ρ K (n+N) m := by
  rw [Nat.add_comm n N]
  simp only [sumFuel,sum_range_add,add_assoc]
  rw [add_comm]
  congr 1;apply sum_congr rfl;intro j _;congr 1;omega

theorem tab_mean (g : Grid L s) (hμ : Slow g.p) (hK : 0 ≤ K) (hp : C ≤ ρ)
    (hc : 0 ≤ C) (hl : load g.p (g.n+g.n) hh ≤ ρ) (hn : n ≤ g.n+g.n) (m : ℕ) :
    g.lot hh (fun a => tab g.p C K a.2 0 (a.1.take n) m) ≤ sumFuel g.p ρ K n m := by
  apply le_trans (b:=g.lot hh (fun a => ∑ i ∈ range n, slot g.p C K a i (n-1-i+m)))
  · apply play_mono
    intro r hr B _
    exact (tab_queue g.p C K (r,B) (by change n ≤ r.length;omega) m).le
  rw [Avg.sum,sumFuel,← Finset.sum_range_reflect (fun j => fuel g.p ρ K (j+m)) n]
  apply sum_le_sum;intro i hi
  have hu := expected g hμ hK hp hc hl ((mem_range.mp hi).trans_le hn) (n-1-i+m)
  exact hu

theorem fuel_total (μ : Mesh L) (n : ℕ) (hρ : 0 ≤ ρ) (hs : 1 ≤ n*μ.d)
    (ht : exp (-K)*(n*μ.d) ≤ 1) :
    sumFuel μ ρ K n 0 ≤ 20000*vol L*ρ*√(n*μ.d) := by
  have hv := vol_pos L
  have ha : √(1+n*μ.d) ≤ 2*√(n*μ.d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by linarith),sq_sqrt (by linarith)];linarith
  have hb : 1 ≤ √(n*μ.d) := by simpa using Real.sqrt_le_sqrt hs
  have hu : ∑ i ∈ range n, μ.d*shade μ i ≤ 2*12*√(n*μ.d) :=
    (shade_total μ n).trans (by linarith)
  rw [← Finset.mul_sum] at hu
  simp only [sumFuel,fuel,add_zero,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,
    ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hv.le hρ),
    mul_le_mul_of_nonneg_left (ht.trans hb) (mul_nonneg hv.le hρ),
    mul_nonneg (mul_nonneg hv.le hρ) (Real.sqrt_nonneg (n*μ.d))]

end Dyson.Stride
