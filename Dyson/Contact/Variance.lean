module
public import Dyson.Contact.Projection

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

theorem centered_pos (hx : 0 ≤ t) : t^2 ≤ 4*(exp t+exp (-t)-2) := by
  have he : 0 ≤ t/2 := by positivity
  have ht : t/2 ≤ exp (t/2)-exp (-(t/2)) := by
    linarith only [Real.add_one_le_exp (t/2),Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)]
  have ha (x : ℝ) : exp x ^ 2 = exp (2*x) := by rw [two_mul,Real.exp_add,sq]
  have hb := pow_le_pow_left₀ he ht 2
  rw [sub_sq,ha,ha,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_neg,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hb
  linarith

theorem squared (t : ℝ) : t^2 ≤ 4*(exp t+exp (-t)-2) := by
  rcases le_total 0 t with ht|ht
  · exact centered_pos ht
  simpa only [neg_sq,neg_neg,add_comm (exp (-t))] using centered_pos (neg_nonneg.mpr ht)

theorem mgf (hs : 0 ≤ s) (hh : 0 ≤ h) (hb : budget s V ≤ 1) (hc : 0 < C)
    (hp : ∀ i, avoidProb L s h i ≤ C) :
    ∀ᶠ g in fine L s, g.lot hh (fun a => exp (current V a)) ≤ 1+4*C := by
  have he := (div_le_iff₀ (fieldZ_positive hs h)).mpr (tilt hs hb hc.le hp)
  have hv : targetZ s h V / fieldZ L s h < 1+4*C := by
    apply he.trans_lt;gcongr;linarith [Real.exp_one_lt_d9]
  filter_upwards [(ratio_limit s h hs V).eventually_le_const hv] with g hg using
    (moment_le _ _ hh _).trans hg

theorem negative (V : Edge L → ℝ) (a : Play L) : current (-V) a = -current V a := by
  simp only [current,Shelter.line,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem combined (hs : 0 ≤ s) (hh : 0 ≤ h) (hb : budget s V ≤ 1) (hc : 0 < C)
    (hp : ∀ i, avoidProb L s h i ≤ C) :
    ∀ᶠ g in fine L s, g.lot hh (fun a => current V a^2) ≤ 32*C ∧
      g.lot hh (fun a => current V a^4) ≤ 256*(2+8*C) := by
  have hn : budget s (-V) ≤ 1 := by simpa only [budget,Pi.neg_apply,mul_neg,cosh_neg] using hb
  filter_upwards [mgf hs hh hb hc hp,mgf hs hh hn hc hp] with g h1 h2
  simp only [negative] at h2
  constructor
  · apply ((g.lot hh).mono (fun a => squared (current V a))).trans
    rw [Avg.scale,Avg.sub,Avg.add,Avg.const];linarith
  apply ((g.lot hh).mono (fun a => exp_fourth (current V a))).trans
  rw [Avg.scale,Avg.add];linarith

end Dyson.Contact
