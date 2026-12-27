module
public import Dyson.Stride.Pair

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

variable {g₀ : Grid L s}

def scale : ℝ := 4000000*(Bloch.coldHeat+1)
theorem scale_pos : 0 < scale := by have := Bloch.coldHeat_pos;unfold scale;positivity

theorem Law.miss_zero (H : Law g₀ hh ρ K J) (hj : 0 < J) :
    miss g₀ hh 0 ≤ scale*vol L*ρ/(((0:ℕ):ℝ)+1)/s := by
  obtain ⟨n,hn⟩ := g₀.even
  have hn' : n+n = g₀.n := by omega
  have hn₁ : n ≤ J*g₀.n := le_trans (b:=g₀.n) (by omega) (Nat.le_mul_of_pos_left _ hj)
  have ht : elapsed g₀ n = s/4 := by
    have he := g₀.dur
    rw [hn,Nat.cast_mul,Nat.cast_ofNat] at he
    unfold elapsed;linarith
  have hu (a : Play L) (x : Site L) : Submarkov (entry g₀ n a x) := course_sub ..
  have hf := H.flat n hn₁ ht.ge
  have hp := pair_bound g₀ hh 0 (entry g₀ n) (entry g₀ n) (by simpa using hn'.symm)
    hf hf hu hu (fun a ha x => by
      simp only [trip,Flood.run,pow_zero,mul_one]
      exact ha.quarter hn' _ _)
  rw [div_div]
  have hm : error g₀ hh (label g₀) (entry g₀ n) n ≤
      400000*vol L*ρ*√(elapsed g₀ n) := by
    have hv := vol_pos L
    have hv' := H.pos
    exact (H.initial hj _ (by omega) ht.ge).trans (by gcongr;norm_num)
  exact combine g₀.time (by rw [ht];have := g₀.time;positivity)
    (by simpa using ht.ge) H.pos hp hm hm

theorem Law.miss_pos (H : Law g₀ hh ρ K J) (hj : j+1 ≤ J) (hj₀ : 0 < j) :
    miss g₀ hh j ≤ scale*vol L*ρ/(((j:ℝ)+1)*s) := by
  have hs := H.big
  have hv := vol_pos L
  have hp := H.pos
  let t := (j:ℝ)*(s/2)
  have ht : 0 < t := by have := g₀.time;unfold t;positivity
  have he : ((j:ℝ)+1)*s/4 ≤ t := by
    unfold t;nlinarith [(by exact_mod_cast hj₀ : (1:ℝ) ≤ j)]
  have hh' : s/4 ≤ t := by unfold t;nlinarith [(by exact_mod_cast hj₀ : (1:ℝ) ≤ j)]
  have hu (k : ℕ) (hk : k ∈ Set.Icc j (j+1)) :
      cap (P g₀.p (k*g₀.n)) (peak t) ∧ error g₀ hh (label g₀)
        (trail g₀ false k) (k*g₀.n) ≤ 400000*vol L*ρ*√t := by
    have hk₁ := hk.2.trans hj
    have hk₂ : t ≤ elapsed g₀ (k*g₀.n) := by
      rw [time_half]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.1) (by linarith)
    constructor
    · intro x y
      have hm := H.flat _ (Nat.mul_le_mul_right _ hk₁) (hh'.trans hk₂) x y
      exact ⟨hm.1,hm.2.trans (peak_mono ht hk₂)⟩
    apply (H.trail_bound _ (hj₀.trans_le hk.1) hk₁).trans
    have hw : √(k*(s/2)) ≤ 2*√t := by
      have hx : (k:ℝ) ≤ 2*j := by exact_mod_cast (show k ≤ 2*j by have := hk.2;omega)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt ht.le,sq_sqrt (by have := g₀.time;positivity)]
      unfold t;nlinarith
    linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hv.le hp)]
  obtain ⟨h₁,h₂⟩ := hu j ⟨le_rfl,by omega⟩
  obtain ⟨h₃,h₄⟩ := hu (j+1) ⟨by omega,le_rfl⟩
  exact combine g₀.time ht he hp (pair_bound g₀ hh j (trail g₀ false (j+1)) (trail g₀ false j) (by ring) h₃ h₁
    (trail_sub g₀ false (j+1)) (trail_sub g₀ false j) (fun a ha x => ha.split x j)) h₄ h₂

end Dyson.Stride
