module
public import Dyson.Drag.Tail
public import Dyson.Core.Ledger.Serial

@[expose] public section
noncomputable section
namespace Dyson.Speed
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

def flow (f : Site L → ℝ) (x : Site L) := ∑ a : Edge L, ends a x * f (swap (some a) x)

def advance (μ : Mesh L) (c : Tick L) (f : Site L → ℝ) (x : Site L) :=
  f x + 9*μ.d*flow f x + 9*strike c x*f (swap c x)

def boost (μ : Mesh L) (Z : Finset (Site L)) : Story L → Site L → ℝ
  | [],_ => 1
  | c::r,x => if x ∈ Z then advance μ c (boost μ Z r) x else 1

theorem flow_nn (h : ∀ i, 0 ≤ f i) (x : Site L) : 0 ≤ flow f x :=
  sum_nonneg fun _ _ => mul_nonneg (ends_nn ..) (h _)

theorem advance_ge (μ : Mesh L) (c : Tick L) (h : ∀ i, 0 ≤ f i) (x : Site L) :
    f x ≤ advance μ c f x := by
  unfold advance
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) μ.nn) (flow_nn h _))).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (strike_nn ..)) (h _)))

theorem boost_ge (μ : Mesh L) (Z : Finset (Site L)) (r : Story L) (x : Site L) :
    1 ≤ boost μ Z r x := by
  induction r generalizing x with
  | nil => exact le_rfl
  | cons c r ih =>
    rw [boost];split
    · exact (ih x).trans (advance_ge μ c (f:=boost μ Z r) (fun i => zero_le_one.trans (ih i)) x)
    exact le_rfl

theorem boost_nn (μ : Mesh L) (Z : Finset (Site L)) (r : Story L) (x : Site L) :
    0 ≤ boost μ Z r x := zero_le_one.trans (boost_ge ..)

theorem off (μ : Mesh L) (r : Story L) (h : x ∉ Z) : boost μ Z r x = 1 := by
  cases r; rfl
  rw [boost,ite_eq_right h]

theorem after (μ : Mesh L) (Z : Finset (Site L)) (r w : Story L) (x : Site L) :
    boost μ Z w x ≤ boost μ Z (r++w) x := by
  induction r with
  | nil => exact le_rfl
  | cons c r ih =>
    by_cases hx : x ∈ Z
    · rw [List.cons_append,boost,ite_eq_left hx];exact ih.trans (advance_ge μ c (boost_nn μ Z (r++w)) x)
    rw [off _ _ hx,off _ _ hx]

theorem advance_mono (μ : Mesh L) (c : Tick L) (h : ∀ i, f i ≤ g i) (x : Site L) :
    advance μ c f x ≤ advance μ c g x := by
  unfold advance flow
  have := μ.hd
  exact add_le_add (add_le_add (h x) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (ends_nn ..)) (by positivity)))
    (mul_le_mul_of_nonneg_left (h _) (mul_nonneg (by norm_num) (strike_nn ..)))

theorem before (μ : Mesh L) (Z : Finset (Site L)) (r w : Story L) (x : Site L) :
    boost μ Z r x ≤ boost μ Z (r++w) x := by
  induction r generalizing x with
  | nil => exact boost_ge ..
  | cons c r ih =>
    rw [List.cons_append,boost,boost];split
    · exact advance_mono _ _ ih _
    exact le_rfl

def light (h : ℝ) (τ : Equiv.Perm (Site L)) (r : Story L) := Layer.phase h (dest r * τ)

theorem light_ge (h : ℝ) (τ : Equiv.Perm (Site L)) (r : Story L) :
    0 ≤ light h τ r := (Layer.phase_pos _ _).le

theorem light_front (h : ℝ) (τ : Equiv.Perm (Site L)) (c : Tick L) (r : Story L) :
    light h τ (c::r) = light h (swap c * τ) r := by rw [light,light,dest,mul_assoc]

theorem ratio (hh : 0 ≤ h) (τ : Equiv.Perm (Site L)) (a : Edge L) (r : Story L) :
    light h τ (some a::r) ≤ 4*light h τ (none::r) := by
  rw [light,light,dest,dest,Gas.swap,Gas.swap,mul_one,mul_assoc,Ledger.swap_right,← mul_assoc]
  exact Ledger.phase_swap hh _ _ _

end Dyson.Speed
