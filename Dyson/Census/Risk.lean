module
public import Dyson.Census.Access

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

def spread (s : ℝ) := Tracks.fee*Calm.tax s (gauge s)+dust s
def tempo (s : ℝ) := Tracks.fee*(exp (-(gauge s))*(1+54*s)^2)+dust s
def couple (C s : ℝ) := Tracks.fee * (exp (-(gauge s/C)) * (exp 1*C)) + dust s

theorem spread_nn (hs : 0 ≤ s) : 0 ≤ spread s := by
  have := Tracks.fee_pos;have := dust_pos s;unfold spread Calm.tax;positivity
theorem tempo_nn (s : ℝ) : 0 ≤ tempo s := by
  have := Tracks.fee_pos;have := dust_pos s;unfold tempo;positivity
theorem couple_nn (hc : 0 ≤ C) (s : ℝ) : 0 ≤ couple C s := by
  have := Tracks.fee_pos;have := dust_pos s;unfold couple;positivity

theorem decays : Fast (fun s => exp (-(gauge s))) := by
  simpa only [zero_sub,one_mul] using quick (show (0:ℝ) < 1 by norm_num) 0

theorem spread_fast : Fast spread := by
  unfold spread Calm.tax
  have ht : Fast (fun s => exp (-(gauge s-12))) := by
    simpa only [one_mul,neg_sub] using quick (show (0:ℝ) < 1 by norm_num) 12
  exact ((ht.mul ((((Size.id.ceil zero_le_one).add (Size.const _)).mul
    (Size.const _)).mul (((Size.const _).add ((Size.const _).mul Size.id)).pow 2))).const _).sum
    dust_fast

theorem tempo_fast : Fast tempo :=
  ((decays.mul (((Size.const _).add ((Size.const _).mul Size.id)).pow 2)).const _).sum dust_fast

theorem couple_fast (hc : 0 < C) : Fast (couple C) := by
  have ht : Fast (fun s => exp (-(gauge s/C))) := by
    apply (quick (show 0 < 1/C by positivity) 0).congr
    filter_upwards with s;congr 1;ring
  exact ((ht.mul (Size.const _)).const _).sum dust_fast

theorem speed_fast : Fast (fun s => exp (486*s-s^2)) := by
  apply decays.mono
  filter_upwards [gauge_size.bound (by norm_num : (0:ℝ) < 1),eventually_ge_atTop (487:ℝ)]
    with s hs ht
  rw [abs_of_pos (exp_pos _),exp_le_exp]
  rw [rpow_one] at hs;nlinarith

theorem incoming_fast {m : ℝ} {R : ℝ → ℕ} (hr : Size m (fun s => (R s:ℝ))) :
    Fast (fun s => incoming s (R s)) := by
  unfold incoming overhead
  simp only [div_eq_mul_inv]
  exact (((((((Size.const _).mul hr).add (Size.const _)).pow 3).mul
    (Size.const _)).mul (Size.const _)).mul_fast speed_fast).mul (Size.const _)

theorem population_size {m : ℝ} {R : ℝ → ℕ} (hm : 0 ≤ m) (hr : Size m (fun s => (R s:ℝ))) :
    Size (3*m) (fun s => population (R s)) :=
  ((((Size.const _).mul hr).add (Size.const _)).pow 3).weaken (by simp [max_eq_left hm])

theorem crowd_fast : Fast (fun s => exp (-(height s:ℝ))) :=
  decays.mono (by filter_upwards with s;rw [abs_of_pos (exp_pos _),exp_le_exp]
                  exact neg_le_neg (Nat.le_ceil _))

end Dyson.Census
