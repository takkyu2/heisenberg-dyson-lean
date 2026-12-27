module
public import Dyson.Census.Piece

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

open Distant

def basic (s : ℝ) := Drag.fare (factor s) (height s)
def strength (s : ℝ) := tiny s + basic s
def influence (s : ℝ) := Distant.toll (factor s) (gauge s) (height s)
def tail (s t : ℝ) := 2*tiny s+basic s/(1+t)
def effect (s : ℝ) (R : ℕ) := 2*tiny s + influence s/(1+R)^2

theorem basic_nn (s : ℝ) : 0 ≤ basic s := Drag.fare_nn (factor_nn _) _
theorem influence_nn (s : ℝ) : 0 ≤ influence s := Distant.toll_nn (factor_nn _) _ _
theorem tiny_nn (s : ℝ) : 0 ≤ tiny s := expense_nn (dust_pos _) (loss_pos ..).le _
theorem strength_nn (s : ℝ) : 0 ≤ strength s := add_nonneg (tiny_nn _) (basic_nn _)
theorem effect_nn (s : ℝ) (R : ℕ) : 0 ≤ effect s R := by
  have := tiny_nn s;have := influence_nn s;unfold effect;positivity
theorem basic_size : Size 0 basic := factor_size.fare
theorem strength_size : Size 0 strength := (small 0).sum basic_size
theorem influence_size : Size 0 influence := factor_size.toll

theorem Piece.tight (h : Piece μ s r B Z i) (hx : Near i x (15*radius s)) :
    |wind μ B r x| ≤ strength s := by
  by_cases he : x ∈ B
  · rw [Drag.blocked μ he,abs_zero];exact strength_nn _
  have ha := abs_sub_le (wind μ B r x) (wind μ Z r x) 0
  simp only [sub_zero] at ha
  exact ha.trans (add_le_add (h.comparison hx he).1 (Drag.amplitude h.group h.time _))

theorem Piece.single (h : Piece μ s r B Z i) (hd : D ⊆ Z) :
    |wind μ D r x| ≤ basic s := Drag.amplitude (h.group.sub hd) h.time _

theorem Piece.decay (h : Piece μ s r B Z i) (hx : Near i x (15*radius s))
    (he : x ∉ B) (hd : D ⊆ Z) (hs : Fenced B D x R) :
    |wind μ B r x-wind μ D r x| ≤ effect s R := by
  have hv := window h.group (fun ht => he (h.sub ht)) (gauge_nn s)
    (show Fenced Z D x R from ⟨hd,fun y hy => hs.2 y (h.sub hy)⟩)
    h.few (dust_pos s) (h.speed x hx) h.time
  apply (abs_sub_le _ (wind μ Z r x) _).trans
  apply (add_le_add (h.comparison hx he).1 hv).trans_eq
  change tiny s+(tiny s+influence s/(1+R)^2) = effect s R
  unfold effect;ring

theorem Piece.lag (h : Piece μ s (r++w) B Z i) (hx : Near i x (15*radius s)) :
    |wind μ B (r++w) x-wind μ B r x| ≤ tail s (duration μ r) := by
  by_cases he : x ∈ B
  · rw [Drag.blocked μ he,Drag.blocked μ he,sub_self,abs_zero]
    have := duration_nn μ r;have := basic_nn s;have := tiny_nn s;unfold tail;positivity
  have ha := (h.comparison hx he).1
  have hb := (h.left.comparison hx he).1
  have hc : |wind μ Z (r++w) x-wind μ Z r x| ≤ basic s/(1+duration μ r) :=
    Drag.lag h.group (fun ht => he (h.sub ht)) h.time
  unfold tail;apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

end Dyson.Census
