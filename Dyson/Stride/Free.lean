module
public import Dyson.Stride.Chain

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

def peak (t : ℝ) := (Bloch.coldHeat+1)/(t*√t)

def elapsed (g : Grid L s) (m : ℕ) := m*g.p.d

structure Law (g : Grid L s) (hh : 0 ≤ h) (ρ K : ℝ) (J : ℕ) extends Regular g hh ρ K where
  big : 4 ≤ s
  weak : ∀ m, m ≤ J*g.n → exp (-K)*elapsed g m ≤ 1
  flat : ∀ m, m ≤ J*g.n → s/4 ≤ elapsed g m → cap (P g.p m) (peak (elapsed g m))
  rent : ∀ j : ℕ, 0 < j → peak (elapsed g (j*g.n)) ≤ ρ ∧
      j*stretch g.p (peak (elapsed g (j*g.n))) K g.n ≤ 1

variable {g₀ : Grid L s} {a₀ : Play L}

theorem positive_peak (t : ℝ) (ht : 0 < t) : 0 < peak t := by
  have := Bloch.coldHeat_pos;unfold peak;positivity

theorem time_half (g : Grid L s) (j : ℕ) :
    elapsed g (j*g.n) = (j:ℝ)*(s/2) := by
  rw [elapsed,Nat.cast_mul,mul_assoc,g.dur]

def mapAt (μ : Mesh L) (m : ℕ) (τ : Equiv.Perm (Site L)) : M (Site L) :=
  of fun x i => P μ m (τ x) i

theorem uniform (μ : Mesh L) (m : ℕ) (τ : Equiv.Perm (Site L)) (i : Site L) :
    traffic (mapAt μ m τ) i = 1 := by
  simp only [traffic,mapAt,Matrix.of_apply]
  rw [Equiv.sum_comp τ (fun j => P μ m j i)]
  simpa only [Flat.symmetry μ m i] using P_one μ m i

theorem map_next (μ : Mesh L) (n m : ℕ) (τ : Equiv.Perm (Site L)) :
    mapAt μ n τ * P μ m = mapAt μ (n+m) τ := by
  ext x i
  simp only [mapAt,Matrix.of_apply,← P_mul,Matrix.mul_apply]

theorem sail_at (μ : Mesh L) (O : Site L → M (Site L)) (τ : Equiv.Perm (Site L))
    (x i : Site L) : sail (mapAt μ 0 τ) O x i = O x (τ x) i := by
  simp [sail_app,mapAt,P_zero,Matrix.one_apply]

theorem peak_at (h : cap (P μ m) C) (τ : Equiv.Perm (Site L)) :
    cap (mapAt μ m τ) C := fun x => h (τ x)

theorem Law.estimate (H : Law g₀ hh ρ K J) (hm : m ≤ J*g₀.n)
    (ht : s/4 ≤ elapsed g₀ m) :
    sumFuel g₀.p ρ K m 0 ≤ 20000*vol L*ρ*√(elapsed g₀ m) :=
  fuel_total _ _ H.pos ((by linarith [H.big] : (1:ℝ) ≤ s/4).trans ht) (H.weak _ hm)

end Dyson.Stride
