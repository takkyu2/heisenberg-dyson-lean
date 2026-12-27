module
public import Dyson.Core.FieldLaw.Small

@[expose] public section
noncomputable section
namespace Dyson.Core.FieldLaw
open Finset Matrix Function Filter Topology Layer Boundary
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r : ℕ} [NeZero L] {s h t x y c d z a b ε η δ κ : ℝ}
open Dyson.Core.Geometry
variable [NeZero k] {w : ι → Point × Fin 3} {G : Signals k ι → ℝ}
variable {Y : Type} [Fintype Y]

def alert (F : Scenario L k → ℝ) (a : ℝ) (u : Scenario L k) : ℝ :=
  if a ≤ F u then 1 else 0

theorem alert_range (F : Scenario L k → ℝ) (a : ℝ) (u : Scenario L k) :
    alert F a u ∈ Set.Icc (0:ℝ) 1 := by unfold alert;split <;> simp

theorem E_add (s h : ℝ) (F G : Scenario L k → ℝ) :
    observe s h (fun u => F u+G u) = observe s h F + observe s h G := by
  simp only [observe,clock_sum,mul_add,sum_add_distrib]

theorem E_scale (s h c : ℝ) (F : Scenario L k → ℝ) :
    observe s h (fun u => c*F u) = c * observe s h F := by
  simp only [observe,clock_sum,Finset.mul_sum,mul_left_comm c]

theorem E_const (hs : 0 ≤ s) (h c : ℝ) :
    observe s h (fun _ : Scenario L k => c) = c := clock_const hs h c

theorem E_abs (hs : 0 ≤ s) (h : ℝ) (F : Scenario L k → ℝ) (a : ℝ) :
    |observe s h F - a| ≤ observe s h (fun u => |F u-a|) := by
  have he : observe s h (fun u => F u-a) = observe s h F-a := by
    simp_rw [sub_eq_add_neg,E_add,E_const hs]
  rw [← he]
  simp only [observe,clock_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun u _ => by rw [abs_mul,abs_of_nonneg ((weights hs h).nonneg u)]

theorem E_truncate (hs : 0 ≤ s) (h : ℝ) {F : Scenario L k → ℝ}
    (ha : 0 ≤ a) (hf : ∀ u, F u ≤ b) :
    observe s h F ≤ a + b * observe s h (alert F a) := by
  have he : observe s h (fun u => a+b*alert F a u) = a+b*observe s h (alert F a) := by
    rw [E_add,E_const hs,E_scale]
  rw [← he]
  apply observe_mono hs
  intro u
  unfold alert
  split <;> linarith [hf u]

theorem center (hs : 0 ≤ s) (h : ℝ) (y : Y → Site L)
    (w : ι → Point × Fin 3) (G : Signals k ι → ℝ) :
    observe s h (totalView (fun i => sight w G (y i))) =
      Fintype.card Y * expectationAt L s h w G := by
  unfold totalView
  rw [observe_sum]
  simp only [sight_eq hs,sum_const,card_univ,nsmul_eq_mul]

theorem centers (hs : 0 ≤ s) (h t : ℝ) (y : Y → Site L)
    (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1) (he : 0 ≤ ε)
    (hv : 0 < (Fintype.card Y:ℝ)) :
    let F := fun i => sight w G (y i)
    |expectationAt L s t w G - expectationAt L s h w G| ≤
      ε+2*observe s t (deviation F ε (observe s h (totalView F))) := by
  intro F
  let V := (Fintype.card Y:ℝ)
  let a := observe s h (totalView F)
  have hn (u) : |totalView F u| ≤ V := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => hG _).trans_eq (by simp [V])
  have ha : |a| ≤ V := by
    unfold a F
    rw [center hs,abs_mul,abs_of_pos hv]
    exact mul_le_of_le_one_right hv.le (observe_abs hs h (fun _ => hG _))
  have hh := (E_abs hs t (totalView F) a).trans (E_truncate hs t
    (mul_nonneg he hv.le) (b:=2*V) (fun u => (abs_sub _ _).trans (by linarith [hn u])))
  apply le_of_mul_le_mul_left _ hv
  have hb : a = V * expectationAt L s h w G := center hs h y w G
  rw [center hs t y w G,hb,← mul_sub,abs_mul,abs_of_pos hv] at hh
  rw [← hb] at hh
  exact hh.trans_eq (by unfold V deviation alert a;ring)

end Dyson.Core.FieldLaw
