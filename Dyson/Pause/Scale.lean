module
public import Dyson.Pause.Fourier
public import Dyson.Pause.Pivot

@[expose] public section
noncomputable section
namespace Dyson.Pause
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
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
open Dyson.Energy (signal leg net strokeAt budget driftNet expense)
open Dyson.Cubic (mode Wave mean mean_sub mean_const mode_zero intCube mode_abs mean_scale)
open Dyson.Collision (spec_nn mean_abs spectral_mono dampStep alpha discount smoothing)
open Dyson.Thermal (heat spectral)
open Dyson.Influx
open Dyson.Information (pick pick_exchange pick_eq Observable Family prior)
open Dyson.Stride (payback Close)
open Dyson.Truncate (Fine cut)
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
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}
variable {K' : ℝ}
variable {ξ : Wave} {f₀ : Family L} {J : ℕ}

def layer (s : ℝ) := Nat.clog 2 ⌈s^(3/25:ℝ)⌉₊
def inner (s : ℝ) : ℕ := 2^(layer s)
def outer (s : ℝ) := ⌈s^(1/4:ℝ)⌉₊
def length (s : ℝ) := s^(49/100:ℝ)
def steps (μ : Mesh L) (s : ℝ) := ⌈length s / μ.d⌉₊

theorem inner_lower (s : ℝ) : s^(3/25:ℝ) ≤ inner s := by
  apply (Nat.le_ceil _).trans;unfold inner layer
  exact Nat.cast_le.mpr (Nat.le_pow_clog (by decide) _)

theorem inner_size : Size (3/25) (fun s => (inner s:ℝ)) := by
  have h := (Size.const 2).mul ((Size.rpow (3/25)).ceil (by norm_num))
  apply (h.weaken (by norm_num : (0:ℝ)+3/25 ≤ 3/25)).mono
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have he := Geometry.clog_bound (show 0 < ⌈s^(3/25:ℝ)⌉₊ by positivity)
  unfold inner layer;exact_mod_cast he

theorem outer_size : Size (1/4) (fun s => (outer s:ℝ)) :=
  (Size.rpow _).ceil (by norm_num)

theorem pop_order : Size (9/25) (fun s => population (inner s)) :=
  (population_size (by norm_num) inner_size).weaken (by norm_num)

theorem upper_size : Size (9/25) (fun s => upper s (inner s)) :=
  (pop_order.mul (clip_size.prod clip_size)).weaken (by norm_num)

theorem length_size : Size (49/100) length := Size.rpow _

theorem steps_le (μ : Mesh L) (hs : 1 ≤ s) :
    length s ≤ steps μ s*μ.d ∧ steps μ s*μ.d ≤ 2*length s := by
  have hd := μ.hd
  have ht : 1 ≤ length s := Real.one_le_rpow hs (by norm_num)
  constructor
  · exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have he := Nat.ceil_lt_add_one (show 0 ≤ length s/μ.d by positivity)
  have hh := mul_le_mul_of_nonneg_right he.le hd.le
  rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at hh
  unfold steps;linarith only [hh,ht,μ.dt]

theorem enough : ∀ᶠ s : ℝ in atTop, 4*length s ≤ s/2 := by
  have hh := ((Size.const 8).mul length_size).bound (by norm_num : (0:ℝ)+49/100 < 1)
  filter_upwards [hh] with s hs;rw [rpow_one] at hs;linarith

theorem room_steps (g : Grid L s) (hs : 1 ≤ s) (he : 4*length s ≤ s/2) :
    steps g.p s + steps g.p s ≤ g.n := by
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_of_mul_le_mul_right _ g.p.hd
  rw [Nat.cast_add,add_mul,g.dur];linarith [(steps_le g.p hs).2]

end Dyson.Pause
