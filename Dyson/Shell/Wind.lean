module
public import Dyson.Shell.Mean

@[expose] public section
noncomputable section
namespace Dyson.Shell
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

attribute [local irreducible] Geometry.ball

theorem wind_empty (μ : Mesh L) (r : Story L) : wind μ ∅ r = 0 := by
  induction r with
  | nil => exact Drag.wind_nil ..
  | cons c r ih =>
    have he : travel ∅ [c] = (∅ : Finset (Site L)) := by simp [travel]
    rw [show c::r = [c]++r from rfl,Drag.wind_join,he,ih,mulVec_zero,add_zero]
    funext i;simp [Drag.wind_one,Drag.pulse_eq,empty_rate]

def occupied (B : Finset (Site L)) (x : Site L) (R : ℕ) := ∃ y ∈ ball x R, y ∈ B

theorem occupied_est (hj : Joint G₁ hh) (x : Site L) (R : ℕ) :
    G₁.lot hh (fun a => Ledger.one (occupied a.2 x R)) ≤ population R*Census.cost s := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (room x R) (Census.cost_pos G₁.time).le)
  apply union_est _ (fun y (a : Play L) => y ∈ a.2) (G₁.lot hh) (ball x R) (fun _ ha => ha)
  intro y _
  simpa using hj {y}

theorem quiet_wind (h : Piece μ s r B Z x) : quiet s (wind μ B r x) (occupied B x) := by
  refine ⟨(h.tight (Near.self ..)).trans (by linarith [strength_nn s]),fun R hR => ?_⟩
  by_cases he : x ∈ B
  · rw [Drag.blocked μ he,abs_zero];exact mul_nonneg (by norm_num) (effect_nn ..)
  have hh : Distant.Fenced B ∅ x R :=
    ⟨empty_subset _,fun y hy hn => False.elim (hR ⟨y,hn,hy⟩)⟩
  have hd := h.decay (Near.self ..) he (empty_subset _) hh
  rw [wind_empty,Pi.zero_apply,sub_zero] at hd
  exact hd.trans (le_mul_of_one_le_left (effect_nn ..) (by norm_num))

def fieldCost (C s : ℝ) := offset C s + cover s*Census.cost s

theorem field_order (hc : 0 < C) : Size (-(3/2)) (fieldCost C) :=
  ((offset_order hc).weaken (by norm_num : (-4:ℝ) ≤ -(3/2))).sum
    ((cover_order.mul cost_size).weaken (by norm_num))

theorem field (hc : Clean G₁ hh C) (hs : Ready s) (m : ℕ) (x : Site L) :
    G₁.lot hh (fun a => wind G₁.p a.2 (a.1.take m) x ^2) ≤ fieldCost C s := by
  let V (a : Play L) := wind G₁.p a.2 (a.1.take m) x
  have hv (a : Play L) : |V a| ≤ 1 + 4*Speed.bound G₁.p (a.1.take m) x :=
    (Speed.wind_bound ..).trans (by linarith [Speed.bound_nn G₁.p (a.1.take m) x])
  have he := average (i:=x) (P:=fun a => occupied a.2 x) (j:=0) (V:=V) (Palm.plain hc hs m)
    hs.1 hv (Census.cost_pos G₁.time).le (fun R => by simpa using occupied_est hc.pins x R)
    (fun _ ha => quiet_wind ha) (fun _ _ hk => by omega)
  simpa only [V,one_mul,pow_zero,div_one,fieldCost] using he

end Dyson.Shell
