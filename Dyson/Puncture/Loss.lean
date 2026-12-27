module
public import Dyson.Puncture.Pins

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

theorem state_pos (D : Finset (Site L)) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 < FreeEnergy.size (state D s h) := by
  rw [state,formula D hs]
  exact mul_pos (gain_pos ..) (pos _ hs hh _)

theorem pair_mean (hx : x ∈ D) (hs : 0 ≤ s) (_hh : 0 ≤ h) (y : Site L) :
    avg (state D s h) (pair x y) = Z D s h (insert y D) / Z D s h D := by
  have he : trace (state D s h * pair x y) = trace (pin (insert y D) * exp (action D s h)) := by
    rw [← holds D s h,trace_mul_cycle,trace_mul_comm _ (pin D),state,← mul_assoc,← mul_assoc,pin_pair hx]
  rw [avg_apply,he,state,formula D hs]
  change FreeEnergy.size (pin (insert y D) * exp (action D s h)) / _ = _
  rw [formula D hs,mul_div_mul_left _ _ (gain_pos _ _ _).ne']

theorem drop_cost (D : Finset (Site L)) (hs : 0 ≤ s) (_hh : 0 ≤ h) (y : Site L) :
    Z D s h D - Z D s h (insert y D) ≤ Z D s h ∅ - Z D s h {y} := by
  have hu := (valid_clock Prod.fst (finish D) hs).nonneg 1
  have hz := Real.exp_pos (-h)
  have ht (σ : Spin (Site L)) :
      0 ≤ (∑ π, if paint (plain π) σ = σ then lawPerm D s π else 0) *
        Real.exp (-h)^(down σ).card := by
    apply mul_nonneg _ (by positivity)
    exact sum_nonneg fun _ _ => by split; exact hu _; exact le_rfl
  simp only [Z,soft_spin,← sum_sub_distrib]
  refine sum_le_sum fun σ _ => ?_
  have := ht σ
  by_cases hy : y ∈ down σ <;> simp [hy]; split_ifs <;> linarith

theorem Span.pair (w : Span L i) (hd : D.card ≤ 2) (hc : Deep i)
    (hs : Bracket s i) (hh : 0 ≤ h) (hz : Real.exp (-h) ≤ topZ L i)
    (hx : x ∈ D) (y : Site L) :
    1 - avg (state D s h) (pair x y) ≤ 2*tight i := by
  rw [pair_mean hx hs.pos.le hh]
  have hp := pos D hs.pos.le hh D
  by_cases hy : y ∈ D
  · rw [insert_eq_of_mem hy,div_self hp.ne',sub_self]; have := tight_pos i; positivity
  rw [sub_le_comm,le_div_iff₀ hp]
  have he := mul_le_mul_of_nonneg_left (insertion hd hs.pos.le hh) (tight_pos i).le
  linarith [w.loss hd hc hs hh hz hy,drop_cost D hs.pos.le hh y]

end Dyson.Puncture
