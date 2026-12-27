module
public import Dyson.Core.Window.Chain

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}

def rate (h c z : ℝ) (k : ℕ) := Real.exp (k*(h*c*(1+z^2))) / z

theorem rate_pos (hz : 1 ≤ z) : 0 < rate h c z k :=
  div_pos (Real.exp_pos _) (by linarith)

theorem rate_up (hz : 1 ≤ z) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hv : T.card ≤ 2) : rate h c z k ^ (J \ T).card ≤ z^2 * rate h c z k ^ J.card := by
  let y := rate h c z k
  have hy : 0 < y := rate_pos hz
  have h1 : 1 ≤ z*y := by
    dsimp [y,rate]
    rw [mul_div_cancel₀ _ (by linarith : z ≠ 0)]
    exact Real.one_le_exp (by positivity)
  let d := J.card - (J \ T).card
  have ha : (J \ T).card ≤ J.card := card_le_card sdiff_subset
  have hd : d ≤ 2 := by
    have he := card_le_card (show J ⊆ (J \ T) ∪ T from fun i hi => by
      by_cases h : i ∈ T <;> simp [h,hi])
    have hn := he.trans (card_union_le _ _)
    unfold d; omega
  have he : 1 ≤ z^2 * y^d := by
    refine (one_le_pow₀ h1 (n := d)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hd) (by positivity)
  calc
    _ ≤ (z^2*y^d) * y^(J \ T).card := le_mul_of_one_le_left (by positivity) he
    _ = _ := by rw [mul_assoc,← pow_add,show d + (J \ T).card = J.card by unfold d; omega]

theorem rate_step (hz : 1 ≤ z) (hc : 0 ≤ c) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hq : q ≤ c*m) : let B := rate h c z k ^ m * b
    B + h * (q * (B + z^2 * B)) ≤ rate h c z (k+1) ^ m * b := by
  intro B
  have hp : 0 ≤ B := mul_nonneg (pow_nonneg (rate_pos hz).le _) hb
  calc
    _ ≤ B + h * ((c*m) * (B + z^2 * B)) := by gcongr
    _ = (m * (h*c*(1+z^2)) + 1) * B := by ring
    _ ≤ Real.exp (m * (h*c*(1+z^2))) * B :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp
    _ = _ := by
      unfold B rate
      rw [Real.exp_nat_mul (h*c*(1+z^2)) m,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
      ring

end Dyson.Core.Window
