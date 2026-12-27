module
public import Dyson.Core.Ergodic.Windows

@[expose] public section
noncomputable section
namespace Dyson.Core.Ergodic
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}

variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {Y : Type} [Fintype Y]
variable {X : Type} [Fintype X] {p : X × Y → Site L} {A B d N : ℕ}

open Real
variable [DecidableEq Y]

theorem control (hs : 0 ≤ s) (h t : ℝ) (x : X → Site L) (y : Y → Point)
    (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1) (he : 0 ≤ ε)
    (hv : 0 < (Fintype.card Y:ℝ)) (hx : 0 < (Fintype.card (X × Y):ℝ))
    (ha : observe s t (alarm s h ε (lattice x y) w G) < ε) :
    expectationAt L s t (spread y w) (batch G (expectationAt L s h w G)) < 3*ε := by
  let a := expectationAt L s h w G
  have hb : |a| ≤ 1 := observe_abs hs h fun _ => hG _
  have hu := E_truncate hs t (mul_nonneg he hx.le) (score_bound (lattice x y) w hG hb)
  rw [score_eq hs _ _ _ _ _ _ hv] at hu
  apply lt_of_mul_lt_mul_left _ hx.le
  apply hu.trans_lt
  change ε*(Fintype.card (X × Y):ℝ) + 2*Fintype.card (X × Y)*
    observe s t (alarm s h ε (lattice x y) w G) < _
  linarith [mul_lt_mul_of_pos_left ha hx]

theorem charge (d : ℕ) (hd : 0 < d) (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (he : ε ∈ Set.Ioc (0:ℝ) 1) (hL : 2 ∣ L)
    (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1)
    (hp : Injective p) (hv : L^3 = Fintype.card (X × Y)*d^3)
    (hx : 0 < (Fintype.card (X × Y):ℝ))
    (hb : log 2 ≤ precision s (Fintype.card ι) ε*h*Fintype.card Y/2) :
    observe s h (alarm s h ε p w G) ≤
      2*exp 1 * scaleTail L h (costRate s (Fintype.card ι) ε d) :=
  (all_signs hs hh he hL w hG hp hx).trans (sign_charge d hd hv hb)

theorem block_large (hA : 0 < a) :
    ∀ᶠ B : ℕ in atTop, 0 < B ∧ log 2 ≤ a*(B:ℝ)^3/2 := by
  have ht := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hA
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (2*log 2))]
    with B hB hb
  change 2*log 2 ≤ a*(B:ℝ)^3 at hb
  exact ⟨hB,by linarith⟩

end Dyson.Core.Ergodic
