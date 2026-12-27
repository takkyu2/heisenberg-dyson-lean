module
public import Dyson.Alarm.Many
public import Dyson.Census.Safe
public import Dyson.Core.Shelves.Towers

@[expose] public section
noncomputable section
namespace Dyson.Ramp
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
open Dyson.Speed
open Dyson.Growth Dyson.Census
open Dyson.Alarm (Quiet Rings Cooled)
open Dyson.Core.Bridge (Thin Ticket Tally Enters Apart book unitAt unit_growth unit_size rangeAt
  range_choice range_power stack book_stack enter_stack tally_stack tax)
open Dyson.Core.Arch (casesAt range_jump range_mono cases_bound safeRate)
open Dyson.Core.Dilute (Bracket Pinned)
open Dyson.Core.Bridge (Tower Tall)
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
variable {S T₀ : Finset (Site L)} {D₀ : ℕ} {M₀ : ℝ} {ι : Site L → Site L}
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {G₁ G₂ : Ticket L} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}

def width (s : ℝ) := ⌈65536*s⌉₊
def cut (s : ℝ) := s^(-(3/25):ℝ)
def slot (s : ℝ) := s^(-36:ℝ)
def stage (g : Grid L s) := ⌈slot s/g.p.d⌉₊

theorem width_size : Size 1 (fun s => (width s:ℝ)) :=
  ((Size.const 65536).mul Size.id).ceil (by norm_num) |>.weaken (by norm_num)
theorem cut_size : Size (-(3/25)) cut := Size.rpow _
theorem slot_size : Size (-36) slot := Size.rpow _

theorem scale_ok : ∀ᶠ s : ℝ in atTop, (tax (width s):ℝ) * cut s ^ 27 ≤ 1/2 := by
  have hu := ((((width_size.pow 3).mul (Size.const ((choices:ℝ)^4))).mul
    (cut_size.pow 27)).to_zero (by norm_num)).eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  simpa only [tax,Nat.cast_mul,Nat.cast_pow] using hu

theorem cool_ok : ∀ᶠ s : ℝ in atTop, exp (486*s)/exp (width s / 16:ℝ) ≤ dust s := by
  filter_upwards [gauge_size.bound (by norm_num : (0:ℝ) < 1),eventually_ge_atTop (0:ℝ)]
    with s hg ht
  rw [rpow_one] at hg
  rw [dust,← exp_sub,exp_le_exp,width]
  linarith [Nat.le_ceil (65536*s)]

theorem hot_ok : ∀ᶠ s : ℝ in atTop, ∀ t : ℝ, t ≤ 2*slot s →
    exp (s^32*(48*t))/s^32 ≤ cut s ^ 218 := by
  have h1 := (((Size.id.pow 32).mul ((Size.const (48*2)).mul slot_size)).to_zero
    (by norm_num)).eventually_le_const (by norm_num : (0:ℝ) < 1)
  have h2 := (((Size.const (exp 1)).div 32).bound
    (by norm_num : (0:ℝ)-32 < -(3/25)*218))
  filter_upwards [h1,h2,eventually_gt_atTop (0:ℝ)] with s ht hu hs t hh
  rw [cut,← Real.rpow_mul_natCast hs.le]
  rw [rpow_ofNat] at hu
  apply le_trans _ hu
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hh] :
    48*t ≤ 48*2*slot s) (by positivity)) ht

structure Base (s : ℝ) : Prop where
  big : 1 ≤ s
  wide : 100 ≤ width s
  low : cut s ∈ Set.Ioc (0:ℝ) (1/2)
  tax : (Bridge.tax (width s):ℝ) * cut s ^ 27 ≤ 1/2
  cool : exp (486*s)/exp (width s / 16:ℝ) ≤ dust s
  pay : dust s ≤ cut s ^ 218
  hot : ∀ t : ℝ, t ≤ 2*slot s → exp (s^32*(48*t))/s^32 ≤ cut s ^ 218
  small : 2*slot s ≤ s
  tiny : slot s ≤ 1/100

theorem base : ∀ᶠ s : ℝ in atTop, Base s := by
  filter_upwards [scale_ok,hot_ok,cool_ok,dust_fast.bound (-(3/25)*218),
    (cut_size.to_zero (by norm_num)).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    (slot_size.to_zero (by norm_num)).eventually_le_const (by norm_num : (0:ℝ) < 1/100),
    eventually_ge_atTop (1:ℝ)] with s ht hu hv hw hy hz hs
  have hp := zero_lt_one.trans_le hs
  refine ⟨hs,?_,⟨rpow_pos_of_pos hp _,hy⟩,ht,hv,?_,hu,by linarith,hz⟩
  · have : (100:ℝ) ≤ width s := by unfold width;linarith [Nat.le_ceil (65536*s)]
    exact_mod_cast this
  rw [cut,← Real.rpow_mul_natCast hp.le];exact hw

end Dyson.Ramp
