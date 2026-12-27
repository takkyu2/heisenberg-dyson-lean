module
public import Dyson.Distant.Horizon

@[expose] public section
noncomputable section
namespace Dyson.Distant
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
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}

open Channel Drag
variable {H : ℝ}

def width (K H : ℝ) := 1+K+H*(10*allowance K+1)

theorem width_ge (hk : 0 ≤ K) (hH : 0 ≤ H) : 1 ≤ width K H := by
  have ha : 0 ≤ allowance K := zero_le_one.trans (allowance_ge hk)
  unfold width;exact le_add_of_le_of_nonneg (by linarith) (by positivity)

def scale (K H t : ℝ) := ⌈width K H * √(2+t)⌉₊

theorem close (h : Grouped μ B r K) (hi : i ∉ B) (hH : 0 ≤ H) (ht : 0 ≤ t)
    (hs : duration μ r ≤ t+1) (he : Fenced B D i (2*scale K H t+1))
    (hh : μ.d*hits r ≤ d^2) (hd : 0 < d) (hc : Speed.bound μ r i ≤ C) :
    |wind μ B r i-wind μ D r i| ≤ expense C d (loss d H) := by
  have ha : 0 ≤ allowance K := zero_le_one.trans (allowance_ge h.nn)
  have hu := h.nn
  have hm := Nat.le_ceil (width K H * √(2+t))
  have hz : K*√(1+duration μ r) ≤ scale K H t := by
    apply le_trans _ hm
    exact mul_le_mul (by unfold width;linarith only [show 0 ≤ H*(10*allowance K+1) by positivity])
      (sqrt_le_sqrt (by linarith only [hs])) (sqrt_nonneg _) (by unfold width;positivity)
  have he' := he.remote μ.wide (r:=r) fun x hx => (h.paths x hx).stays hu hz
  have hR : H*(10*allowance K+√(1+(t+1))) ≤ scale K H t := by
    apply le_trans _ hm;rw [show 1+(t+1)=2+t by ring]
    have hl : 1 ≤ √(2+t) := by rw [Real.one_le_sqrt];linarith
    unfold width
    linarith only [le_mul_of_one_le_right (show 0 ≤ H*(10*allowance K) by positivity) hl,
      mul_nonneg (show 0 ≤ 1+K by positivity) (sqrt_nonneg (2+t))]
  exact (controlled (h.regular _ he.1) hi he' (by positivity) hs hR hh hd hc).1

theorem bridge (h : Grouped μ B r K) (hi : i ∉ B) (hH : 0 ≤ H) (ht : 0 ≤ t)
    (he : Fenced B D i (2*scale K H t+1)) (hh : μ.d*hits r ≤ d^2)
    (hd : 0 < d) (hc : Speed.bound μ r i ≤ C) (hn : 1+duration μ r ≤ 2^n) :
    |wind μ B r i-wind μ D r i| ≤ expense C d (loss d H) + 2*fare K n/(1+t) := by
  have hf := fare_nn h.nn n
  by_cases hu : t < duration μ r
  · obtain ⟨a,b,rfl,ha,hu,_⟩ := Grain.split μ r ht hu
    have hl : μ.d*hits a ≤ d^2 := by
      rw [hits_join,mul_add] at hh
      exact (le_add_of_nonneg_right (mul_nonneg μ.nn (hits_nn b))).trans hh
    have hv := close h.left hi hH ht hu he hl hd ((Speed.left μ a b i).trans hc)
    have hy := (abs_le.mp (lag h hi hn))
    have hx := (abs_le.mp (lag (h.sub he.1) (fun hx => hi (he.1 hx)) hn))
    have hw := div_le_div_of_nonneg_left hf (by positivity) (add_le_add_right ha.le 1)
    rw [mul_div_assoc]
    apply abs_le.mpr
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hw,(abs_le.mp hv).1,(abs_le.mp hv).2]
  exact le_add_of_le_of_nonneg (close h hi hH ht (by linarith) he hh hd hc) (by positivity)

end Dyson.Distant
