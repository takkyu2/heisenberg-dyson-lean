module
public import Dyson.Census.Safe

@[expose] public section
noncomputable section
namespace Dyson.Census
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
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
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
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}

structure Scope (s : ℝ) : Prop where
  one : 1 ≤ s
  high : 4 ≤ gauge s
  large : 1 ≤ radius s
  time : 1+s ≤ (2:ℝ)^height s
  region : 40*(radius s:ℝ)+2*s^2+2 ≤ city s
  bound : gauge s*(10*Channel.allowance (factor s)+√(1+s)) ≤ radius s

theorem scope : ∀ᶠ s in atTop, Scope s := by
  have hh : Size 2 (fun s => 40*(radius s:ℝ)+2*s^2+2) :=
    ((((Size.const _).mul radius_size).add ((Size.const _).mul (Size.id.pow 2))).add
      (Size.const _)).weaken (by norm_num)
  have ht : Size 0 (fun s => 10*Channel.allowance (factor s)) :=
    (Size.const _).prod factor_size.allowance
  filter_upwards [eventually_ge_atTop (1:ℝ),gauge_inf.eventually (eventually_ge_atTop 4),
    pow_height,hh.bound (by norm_num : (2:ℝ) < 3),ht.bound (by norm_num : (0:ℝ) < 1/2)]
    with s hs hg hw hf ha
  have hp := zero_le_one.trans hs
  rw [rpow_ofNat] at hf
  rw [← sqrt_eq_rpow] at ha
  have hr := Nat.le_ceil (4*gauge s*√(1+s))
  have hy : 1 ≤ √(1+s) := by rw [Real.one_le_sqrt];linarith
  refine ⟨hs,hg,?_,hw,hf.trans (Nat.le_ceil _),?_⟩
  · have h' : (1:ℝ) ≤ radius s := (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 4*gauge s by linarith) hy).trans hr
    exact_mod_cast h'
  apply le_trans _ hr
  have ht' := ha.trans (sqrt_le_sqrt (le_add_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num)))
  linarith only [mul_le_mul_of_nonneg_left ht' (gauge_nn s),
    mul_nonneg (gauge_nn s) (sqrt_nonneg (1+s))]

theorem Scope.city (hs : Scope s) : 40*radius s ≤ Growth.city s := by
  have he : 40*(radius s:ℝ) ≤ Growth.city s := by linarith only [hs.region,sq_nonneg s]
  exact_mod_cast he

theorem Scope.quota (hs : Scope s) : 3*gauge s ≤ Growth.quota s := by
  have ht := hs.high
  exact le_trans (by nlinarith : 3*gauge s ≤ (gauge s)^2)
    (pow_le_pow_right₀ (by linarith : 1 ≤ gauge s) (by decide : 2 ≤ 7))

theorem Scope.stay (_hs : Scope s) (he : Envelope μ x r (3*gauge s)) (ht : duration μ r ≤ s) :
    stays x r (radius s) := by
  have := gauge_nn s
  apply he.stays (by positivity)
  apply le_trans _ (Nat.le_ceil (4*gauge s*√(1+s)))
  exact mul_le_mul (by linarith) (sqrt_le_sqrt (by linarith)) (sqrt_nonneg _) (by positivity)

end Dyson.Census
