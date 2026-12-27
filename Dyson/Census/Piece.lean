module
public import Dyson.Census.Under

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
attribute [local irreducible] Geometry.ball

structure Piece (μ : Mesh L) (s : ℝ) (r : Story L) (B Z : Finset (Site L)) (i : Site L) : Prop where
  scope : Scope s
  dur : duration μ r ≤ s
  group : Grouped μ Z r (factor s)
  few : μ.d*hits r ≤ dust s^2
  near : ∀ x, Near i x (15*radius s) → Remote B Z x (radius s) r
  speed : ∀ x, Near i x (15*radius s) → Speed.bound μ r x ≤ s^2

theorem Under.piece (h : Under μ s r B i) (he : r = u++w++v) :
    Piece μ s w (travel B u) (travel (patch s i B) u) i := by
  subst r
  refine ⟨h.scope,?_,h.group.left.right,?_,?_,?_⟩
  · have ht := h.dur
    rw [duration_join,duration_join] at ht;linarith only [ht,duration_nn μ u,duration_nn μ v]
  · have ht := h.hits
    rw [hits_join,hits_join] at ht
    linarith only [ht,mul_nonneg μ.nn (hits_nn u),mul_nonneg μ.nn (hits_nn v)]
  · intro x hx
    refine ⟨(Rotation.travel_subset _).mpr inter_subset_right,fun a b hw y hy hn => ?_⟩
    rw [← travel_join] at hy ⊢
    exact h.retain (u:=u++a) (v:=b++v) (by simp [hw]) hy
      ((hx.trans hn).mono (by have := h.scope.large;omega))
  intro x hx
  exact (Speed.right μ u w x).trans ((Speed.left ..).trans
    (h.shield.1.2.2.here (hx.mono (by omega))))

theorem Under.full (h : Under μ s r B i) : Piece μ s r B (patch s i B) i := by
  simpa only [travel_nil] using h.piece (u:=[]) (w:=r) (v:=[]) (by simp)

theorem Piece.left (h : Piece μ s (r++w) B Z i) : Piece μ s r B Z i := by
  refine ⟨h.scope,?_,h.group.left,?_,fun x hx => (h.near x hx).left,
    fun x hx => (Speed.left ..).trans (h.speed x hx)⟩
  · have ht := h.dur;rw [duration_join] at ht;linarith only [ht,duration_nn μ w]
  have ht := h.few;rw [hits_join] at ht;linarith only [ht,mul_nonneg μ.nn (hits_nn w)]

theorem Piece.time (h : Piece μ s r B Z i) : 1+duration μ r ≤ (2:ℝ)^height s :=
  (add_le_add (le_refl _) h.dur).trans h.scope.time

theorem Piece.sub (h : Piece μ s r B Z i) : Z ⊆ B := (h.near i (Near.self ..)).1

theorem Piece.comparison (h : Piece μ s r B Z i) (hx : Near i x (15*radius s)) (he : x ∉ B) :
    |wind μ B r x-wind μ Z r x| ≤ tiny s ∧
    ∑ j, |course μ B r x j-course μ Z r x j| ≤ 2*loss (dust s) (gauge s) :=
  controlled h.group.reg he (h.near x hx) (zero_le_one.trans h.scope.one)
    h.dur h.scope.bound h.few (dust_pos _) (h.speed x hx)

end Dyson.Census
