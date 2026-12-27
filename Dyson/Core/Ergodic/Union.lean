module
public import Dyson.Core.Ergodic.Signs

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

def alarm (s h ε : ℝ) (p : X × Y → Site L) (w : ι → Point × Fin 3)
    (G : Signals k ι → ℝ) :=
  alert (score p w G (expectationAt L s h w G)) (ε*Fintype.card (X × Y))

theorem all_signs (hs : 0 ≤ s) (hh : h ∈ Set.Ioc (0:ℝ) 1) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hL : 2 ∣ L) (w : ι → Point × Fin 3) (hG : ∀ u, |G u| ≤ 1) (hp : Injective p)
    (hv : 0 < (Fintype.card (X × Y):ℝ)) :
    observe s h (alarm s h ε p w G) ≤ 2^(Fintype.card X) *
      (2*exp 1 * exp (-(precision s (Fintype.card ι) ε*h*Fintype.card (X × Y)))) := by
  apply (observe_mono hs h (sign_bound hs h ε p w G)).trans
  rw [observe_sum]
  let R := 2*exp 1 * exp (-(precision s (Fintype.card ι) ε*h*Fintype.card (X × Y)))
  refine le_trans (b:=∑ _ : X → Bool, R) (sum_le_sum fun b _ => ?_) ?_
  · have H := factor_local (local_sight w hp hG) (r:=fun i => flip (b i.1)) (fun _ => flip_abs _)
    exact H.tail hL hs hh he hv
  simp [R]

def costRate (s K ε : ℝ) (d : ℕ) := precision s K ε / (2*(d:ℝ)^3)

theorem costRate_pos (hs : 0 ≤ s) (he : 0 < ε) (hd : 0 < d) (K : ℝ) (hk : 0 ≤ K) :
    0 < costRate s K ε d := div_pos (precision_pos hs hk he) (by positivity)

theorem sign_charge (d : ℕ) (hd : 0 < d) {K : ℝ}
    (hv : L^3 = Fintype.card (X × Y)*d^3)
    (hb : log 2 ≤ precision s K ε*h*Fintype.card Y/2) :
    2^(Fintype.card X) * (2*exp 1*exp (-(precision s K ε*h*Fintype.card (X × Y)))) ≤
    2*exp 1 * scaleTail L h (costRate s K ε d) := by
  rw [mul_left_comm,scaleTail]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (2:ℝ)^Fintype.card X = exp (Fintype.card X * log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)],← Real.exp_add,Real.exp_le_exp]
  have he : (L:ℝ)^3 = (Fintype.card (X × Y):ℝ)*(d:ℝ)^3 := by exact_mod_cast hv
  rw [he,costRate,Fintype.card_prod,Nat.cast_mul]
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hu : ∀ z : ℝ, z / (2*(d:ℝ)^3) * h *
      (Fintype.card X * (Fintype.card Y:ℝ)*(d:ℝ)^3) =
      z*h*Fintype.card Y/2*Fintype.card X := by intro z;field_simp
  rw [hu]
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))]

end Dyson.Core.Ergodic
