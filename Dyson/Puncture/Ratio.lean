module
public import Dyson.Puncture.Boundary

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m N j k K T U i : ℕ} [NeZero L] {t z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}
open Dyson.Core.HalfPlane
open scoped Matrix.Norms.Operator
open Dyson.Core.Quantum Dyson.Core.FreeEnergy NormedSpace
variable {h : ℝ} {x y : Site L}

theorem Span.ratio (w : Span L i) (hd : D.card ≤ 2) (hc : Deep i)
    (hs : Bracket s i) (hh : 0 ≤ h) (hz : Real.exp (-h) ≤ topZ L i)
    (hi : 24*2^88 ≤ dyad i) :
    Z D s h ∅ ≤ 4*Real.exp 1 * Z ∅ s h (∅ : Finset (Site L)) := by
  have hp := state_pos D hs.pos.le hh
  have hb := restricted (action_self D s h) (torusOp_hermitian L s h)
    (state_herm D s h) hp (pinned_state D s h)
  have h₁ : 24*s*tight i ≤ 1 := by
    have ht := dyad_pos i
    rw [tight,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [hs.2,mul_le_mul_of_nonneg_right hi (pow_nonneg ht.le 8)]
  have ht : Real.log (FreeEnergy.size (state D s h)) ≤ 1 + logZ (torusOp L s h) := by
    linarith [w.shift hd hc hs hh hz]
  have he := Real.exp_le_exp.mpr ht
  rw [Real.exp_log hp,Real.exp_add,logZ,Real.exp_log (trExp_pos (torusOp_hermitian L s h)),
    state,formula D hs.pos.le,← action_empty,tr_balance _ hs.pos.le,mul_left_comm] at he
  have hu := le_of_mul_le_mul_left he (gain_pos L s h)
  exact (insertion hd hs.pos.le hh).trans ((mul_le_mul_of_nonneg_left hu
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (mul_assoc ..).symm)

theorem blank (L : ℕ) [NeZero L] (s h : ℝ) :
    Z ∅ s h (∅ : Finset (Site L)) = pinZ L s h ∅ := by
  have he : finish (∅ : Finset (Site L)) = tip := by funext e; simp [finish,usable]
  rw [Z,lawPerm,he]; rfl

theorem static : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → ∀ᶠ k in atTop,
    ∀ D : Finset (Site (side k)), D.card ≤ 2 →
      Z D s h ∅ ≤ 4*Real.exp 1 * pinZ (side k) s h ∅ := by
  filter_upwards [bracket_eventually (deep_eventually.and
    (dyad_top.eventually (eventually_ge_atTop (24*2^88))))] with s hs
  obtain ⟨i,hi,hc,hu⟩ := hs
  intro h hh
  have hz := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  filter_upwards [side_top.eventually (span_large hc.toCold),
    side_top.eventually (end_eventually (tight_pos i) hz (length i))] with k hw he D hd
  rw [← blank]
  exact (hw inferInstance).ratio hd hc hi hh.le (he inferInstance) hu

end Dyson.Puncture
