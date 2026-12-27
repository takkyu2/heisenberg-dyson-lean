module
public import Dyson.Census.Falling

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

attribute [local irreducible] Geometry.ball

def population (R : ℕ) := (2*(R:ℝ)+1)^3

theorem population_nn (R : ℕ) : 0 ≤ population R := by unfold population;positivity

theorem room (i : Site L) (R : ℕ) : ((ball i R).card:ℝ) ≤ population R := by
  unfold population;exact_mod_cast ball_bound i R

theorem radius_bound (hs : 1 ≤ s) (he : 1 ≤ gauge s) :
    population (20*radius s) ≤ (500*gauge s)^3 * s^(3/2:ℝ) := by
  have hp : 0 < s := by linarith
  have ht : √(1+s) ≤ 2*√s := by
    rw [Real.sqrt_le_iff];exact ⟨by positivity,by nlinarith [Real.sq_sqrt hp.le]⟩
  have hu := gauge_nn s
  have hr := Nat.ceil_lt_add_one (show 0 ≤ 4*gauge s*√(1+s) by positivity)
  have hv : 1 ≤ √s := by rw [Real.one_le_sqrt];exact hs
  have ha : s^(3/2:ℝ) = (√s)^3 := by
    rw [sqrt_eq_rpow,← Real.rpow_natCast (s^(1/2:ℝ)) 3,← Real.rpow_mul hp.le]
    norm_num
  rw [ha,← mul_pow,population,Growth.radius];push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith only [hr,mul_le_mul_of_nonneg_left ht hu,one_le_mul_of_one_le_of_one_le he hv]

def amount := 500^3 * (2*(2+Cmag))

theorem allowance : ∀ᶠ s in atTop,
    0 < quota s/2 ∧ quota s/2 + height s ≤ quota s ∧
    population (20*radius s)*(height s*cost s) ≤ quota s/2*exp (-1) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),gauge_inf.eventually (eventually_ge_atTop (4:ℝ)),
    gauge_inf.eventually (eventually_ge_atTop (2*amount/exp (-1)))] with s hs he ha
  have hg : 1 ≤ gauge s := by linarith
  have hu := gauge_nn s
  have hp : 0 < s := by linarith
  have ht : (height s:ℝ) ≤ 2*gauge s := (Nat.ceil_lt_add_one hu).le.trans (by linarith)
  have hl := pow_le_pow_right₀ hg (by decide : 2 ≤ 7)
  refine ⟨by unfold quota;positivity,by unfold quota;nlinarith,?_⟩
  have hc := cost_pos hp
  apply (mul_le_mul (radius_bound hs hg) (mul_le_mul_of_nonneg_right ht hc.le)
    (by positivity) (by positivity)).trans
  have hq : (500*gauge s)^3*s^(3/2:ℝ)*(2*gauge s*cost s) = amount*(gauge s)^4 := by
    unfold amount cost;field_simp
  rw [hq,quota]
  have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀ (exp_pos _)).mp ha)
    (show 0 ≤ (gauge s)^4 by positivity)
  linarith only [hv,mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hg (by decide : 5 ≤ 7)) (exp_pos (-1)).le]

theorem crowd : ∀ᶠ s in atTop, ∀ {L : ℕ} [NeZero L] {h : ℝ} {hh : 0 ≤ h} {g : Grid L s},
    Joint g hh → ∀ i : Site L,
      g.lot hh (fun a => Ledger.one (crowded (ball i (20*radius s)) a.2 (quota s))) ≤
      exp (-(height s:ℝ)) := by
  filter_upwards [allowance] with s hs L _ h hh g hj i
  apply hj.crowd _ hs.1 hs.2.1
  have := cost_pos g.time
  exact (mul_le_mul_of_nonneg_right (room i _) (by positivity)).trans hs.2.2

end Dyson.Census
