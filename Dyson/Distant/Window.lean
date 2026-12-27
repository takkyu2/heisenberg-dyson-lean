module
public import Dyson.Distant.Range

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

def toll (K H : ℝ) (n : ℕ) := 2*fare K n*(10*width K H)^2

theorem toll_nn (hk : 0 ≤ K) (H : ℝ) (n : ℕ) : 0 ≤ toll K H n := by
  have := fare_nn hk n;unfold toll;positivity

def decay (K H : ℝ) (n R : ℕ) := toll K H n/(1+(R:ℝ))^2

theorem cutoff (hk : 0 ≤ K) (hH : 0 ≤ H) (ht : 1 ≤ t)
    (he : 10*width K H*t = 1+R) : 2*scale K H (t^2)+1 ≤ R := by
  have hw := width_ge hk hH
  have hv : √(2+t^2) ≤ 2*t := by
    rw [Real.sqrt_le_iff];constructor <;> nlinarith
  have hs := Nat.ceil_lt_add_one (show 0 ≤ width K H * √(2+t^2) by
    exact mul_nonneg (zero_le_one.trans hw) (sqrt_nonneg _))
  have hq := mul_le_mul_of_nonneg_left hv (zero_le_one.trans hw)
  unfold scale
  have hh : (2:ℝ)*⌈width K H * √(2+t^2)⌉₊+1 ≤ R := by
    linarith only [he,hs,hq,one_le_mul_of_one_le_of_one_le hw ht]
  exact_mod_cast hh

theorem window (h : Grouped μ B r K) (hi : i ∉ B) (hH : 0 ≤ H)
    (he : Fenced B D i R) (hh : μ.d*hits r ≤ d^2)
    (hd : 0 < d) (hc : Speed.bound μ r i ≤ C) (hn : 1+duration μ r ≤ 2^n) :
    |wind μ B r i-wind μ D r i| ≤ expense C d (loss d H) + decay K H n R := by
  have hw : 0 < width K H := zero_lt_one.trans_le (width_ge h.nn hH)
  have hf := fare_nn h.nn n
  let t := (1+R:ℝ)/(10*width K H)
  have ht : 0 < t := by unfold t;positivity
  by_cases ha : 1 ≤ t
  · have he' : 10*width K H*t = 1+R := by unfold t;field_simp
    apply (bridge h hi hH (sq_nonneg _) (he.mono (cutoff h.nn hH ha he')) hh hd hc hn).trans
    apply add_le_add (le_refl _)
    apply (div_le_div_of_nonneg_left (show 0 ≤ 2*fare K n by positivity)
      (show 0 < t^2 by positivity) (le_add_of_nonneg_left zero_le_one)).trans_eq
    unfold t decay toll;field_simp
  apply le_add_of_nonneg_of_le (expense_nn hd (loss_pos ..).le _)
  apply (abs_sub ..).trans
  apply (add_le_add (amplitude h hn i) (amplitude (h.sub he.1) hn i)).trans
  rw [← two_mul,decay,toll,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((div_lt_iff₀ (show 0 < 10*width K H by positivity)).mp (not_le.mp ha) |>.le.trans
      (by rw [one_mul])) 2) (by positivity)

end Dyson.Distant
