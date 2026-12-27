module
public import Dyson.Shell.Excess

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

def axis (a : Edge L) := axial (aim a.2)
def residual (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (a : Edge L) :=
  excess μ B r a.1 (tip a) (axis a)+excess μ B r (tip a) a.1 (-axis a)

def share (C s : ℝ) := offset C s + cover s*(8*(2*Census.cost s)^2)
def pairCost (C s : ℝ) := 4*share C s

theorem axis_abs (a : Edge L) : |axis a| ≤ 1 := Drag.ax_unit _

theorem near_end (hL : 3 ≤ L) (a : Edge L) : Near a.1 (tip a) 1 := by
  simpa only [Gas.swap,Equiv.swap_apply_left] using step_one hL (some a) a.1

theorem share_nn (C s : ℝ) : 0 ≤ share C s :=
  add_nonneg (offset_nn ..) (mul_nonneg (cover_nn _) (by positivity))

theorem pair_nn (C s : ℝ) : 0 ≤ pairCost C s := mul_nonneg (by norm_num) (share_nn ..)

theorem pair_order (hc : 0 < C) : Size (-3) (pairCost C) := by
  have he : Size (-3) (fun s => cover s*(8*(2*Census.cost s)^2)) :=
    (cover_order.mul ((Size.const _).mul (((Size.const _).mul cost_size).pow _))).weaken
      (by norm_num)
  exact ((Size.const _).mul (((offset_order hc).weaken (by norm_num : (-4:ℝ) ≤ -3)).sum
    he)).weaken (by norm_num)

theorem share_bound (h : View G₁ hh C m W₁) (hs : Scope s)
    (ht : |t| ≤ 1) (hn : Near x y 1) (hne : x ≠ y) :
    G₁.lot hh (fun a => W₁ a.1*excess G₁.p a.2 (a.1.take m) x y t ^2) ≤ share C s := by
  have he := average (i:=x) (x:=x) (j:=0)
    (V:=fun a => excess G₁.p a.2 (a.1.take m) x y t) (P:=fun a => second a.2 x y)
    h hs (fun a => excess_abs ht (Speed.wind_bound ..) (Speed.wind_bound ..))
    (by positivity : 0 ≤ 8*(2*Census.cost s)^2) (second_est h x y)
    (fun _ hp => quiet_excess hp ht hn hne) (fun _ _ hk => by omega)
  simpa only [pow_zero,div_one,share] using he

theorem pair_bound (h : View G₁ hh C m W₁) (hs : Scope s) (e : Edge L) :
    G₁.lot hh (fun a => W₁ a.1*residual G₁.p a.2 (a.1.take m) e ^2) ≤ pairCost C s := by
  have ht := G₁.p.wide
  have hu := share_bound h hs (axis_abs e) (near_end ht e) (endpoints ht e)
  have hv := share_bound h hs (show |-axis e| ≤ 1 by rw [abs_neg];exact axis_abs e)
    (near_end ht e).symm (endpoints ht e).symm
  have he := mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num : (0:ℝ) ≤ 2)
  rw [← Avg.add,← Avg.scale] at he
  apply le_trans _ (he.trans_eq (by unfold pairCost;ring))
  apply Avg.mono;intro a
  rw [← mul_add,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (h.nn _)
  unfold residual
  nlinarith only [sq_nonneg (excess G₁.p a.2 (a.1.take m) e.1 (tip e) (axis e)-
    excess G₁.p a.2 (a.1.take m) (tip e) e.1 (-axis e))]

end Dyson.Shell
