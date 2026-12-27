module
public import Dyson.Core.Ergodic.Union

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

variable [DecidableEq Y]
def spread (y : Y → Point) (w : ι → Point × Fin 3) (i : Y × ι) : Point × Fin 3 :=
  (y i.1 + (w i.2).1, (w i.2).2)

def batch (G : Signals k ι → ℝ) (a : ℝ) (u : Signals k (Y × ι)) :=
  |∑ j : Y, (G (pull (Prod.mk j) u) - a)| / Fintype.card Y

def lattice (x : X → Site L) (y : Y → Point) (i : X × Y) := x i.1 + proj L (y i.2)

theorem focused (y : Y → Point) (w : ι → Point × Fin 3) (x : Site L) (j : Y)
    (u : Scenario L k) :
    pull (Prod.mk j) (pull (spot x ∘ spread y w) u) =
      pull (spot (x+proj L (y j)) ∘ w) u := by
  rw [pull_comp]
  congr 1
  funext i
  simp [spread,spot,add_assoc]

theorem window (x : X → Site L) (y : Y → Point) (w : ι → Point × Fin 3)
    (G : Signals k ι → ℝ) (a : ℝ) (v : X) (u : Scenario L k)
    (hv : 0 < (Fintype.card Y:ℝ)) :
    |group (lattice x y) w G a v u| =
      (Fintype.card Y:ℝ) * sight (spread y w) (batch G a) (x v) u := by
  simp only [group,sight,batch,focused,lattice,mul_div_cancel₀ _ hv.ne']

theorem score_eq (hs : 0 ≤ s) (t : ℝ) (x : X → Site L) (y : Y → Point)
    (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) (a : ℝ)
    (hv : 0 < (Fintype.card Y:ℝ)) :
    observe s t (score (lattice x y) w G a) =
      Fintype.card (X × Y) * expectationAt L s t (spread y w) (batch G a) := by
  unfold score
  rw [observe_sum]
  simp only [window x y w G a _ _ hv,E_scale,sight_eq hs,Fintype.card_prod,Nat.cast_mul,
    sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem batch_diff (a b : ℝ) (G : Signals k ι → ℝ) (u : Signals k (Y × ι))
    (hv : 0 < (Fintype.card Y:ℝ)) : batch G a u ≤ batch G b u + |a-b| := by
  unfold batch
  rw [div_le_iff₀ hv,add_mul,div_mul_cancel₀ _ hv.ne']
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine (abs_sub_le _ ((Fintype.card Y:ℝ)*b) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos hv,abs_sub_comm b,mul_comm (Fintype.card Y:ℝ) |a-b|]

theorem expectation_diff (hs : 0 ≤ s) (t : ℝ) (y : Y → Point) (w : ι → Point × Fin 3)
    (G : Signals k ι → ℝ) (a b : ℝ) (hv : 0 < (Fintype.card Y:ℝ)) :
    expectationAt L s t (spread y w) (batch G a) ≤
      expectationAt L s t (spread y w) (batch G b) + |a-b| := by
  unfold expectationAt
  rw [← E_const (L:=L) (k:=k) hs t |a-b|,← E_add]
  exact observe_mono hs t (fun u => batch_diff a b G _ hv)

end Dyson.Core.Ergodic
