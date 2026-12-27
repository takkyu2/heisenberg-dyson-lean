module
public import Dyson.Core.Turns.Atoms

@[expose] public section
noncomputable section
namespace Dyson.Core.Turns
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Pass Flight Real
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {i j k : α}
variable {K X Y P U W H D B C : M α} {f g : α → ℝ} {r z a b c u v w t : ℝ} {L n : ℕ}


variable {s : Frame α L}

def residue (L : ℕ) (t : ℝ) := 16 * exp (-(t*L/2)) / t^2

theorem residue_pos (L : ℕ) (t : ℝ) : 0 ≤ residue L t := by unfold residue; positivity

theorem vanish (ht : 0 < t) {d : ℤ} (he : (d:ZMod L) = 0) :
    (d:ℝ)^2 ≤ residue L t*(exp (t*d)+exp (-(t*d))) := by
  by_cases hd : d = 0
  · rw [hd]; norm_num; exact residue_pos _ _
  have hp : (L:ℝ) ≤ |(d:ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hd)
      (show (L:ℤ) ∣ |d| from by
        have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
        rcases abs_choice d with hd|hd <;> rw [hd] <;> simpa using hx)
  let x := |(d:ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have hb : t*x/4 ≤ exp (t*x/4) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hu : exp (t*x) ≤ exp (t*d)+exp (-(t*d)) := by
    unfold x
    rcases le_total 0 (d:ℝ) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h,mul_neg]; exact le_add_of_nonneg_left (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (residue_pos _ _))
  rw [← sq_abs]
  change x^2 ≤ _
  rw [residue,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← exp_add]
  have hg := pow_le_pow_left₀ (show 0 ≤ t*x/4 by positivity) hb 2
  rw [sq (exp _),← exp_add] at hg
  have hh : t*x/4+t*x/4 ≤ -(t*L/2)+t*x := by
    change (L:ℝ) ≤ x at hp
    nlinarith
  linarith [hg.trans (exp_le_exp.mpr hh)]

theorem link.diagonal (h : link s i i a b c u v) (ht : 0 < s.rate) :
    |b| ≤ c ∧ c ≤ residue L s.rate * (u+v) := by
  constructor
  · have hx (d : ℤ) : (d:ℝ) ≤ (d:ℝ)^2 ∧ -(d:ℝ) ≤ (d:ℝ)^2 := by
      have h₁ : d ≤ d^2 := by nlinarith
      have h₂ : -d ≤ d^2 := by nlinarith
      exact_mod_cast And.intro h₁ h₂
    have h₁ := h 0 1 1 0 0 (by intro d _; simp;linarith [(hx d).2])
    have h₂ := h 0 (-1) 1 0 0 (by intro d _; simp;linarith [(hx d).1])
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he := h 0 0 (-1) (residue L s.rate) (residue L s.rate) (by
    intro d hd
    have hn : (d : ZMod L) = 0 := left_eq_add.mp hd
    dsimp
    rw [add_sub_cancel_right,add_sub_cancel_right]
    linarith [vanish ht hn])
  linarith

theorem Bound.diagonal (h : Bound s K X Y H D) (ht : 0 < s.rate) :
    |trace X| ≤ trace Y ∧ trace Y ≤ residue L s.rate * (trace H+trace D) := by
  simp only [trace,diag_apply,← sum_add_distrib,Finset.mul_sum]
  exact ⟨(abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ((h i i).diagonal ht).1),
    sum_le_sum fun i _ => ((h i i).diagonal ht).2⟩

end Dyson.Core.Turns
