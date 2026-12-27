module
public import Dyson.Bloch.Feed

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network

variable {B C : Finset (Site L)} {W U : M (Site L)} {w f : Site L → ℝ}
variable {s p z : ℝ} {k n N t : ℕ} {v : Track L}

def shade (v : Track L) (N k n : ℕ) := (∑ i ∈ range N, damage (v.state i) k n)/N

theorem weather_eq (hv : v.state N = v.state 0) (k n : ℕ) :
    weather v N k n = shade v N k n := by
  have ht := sum_range_succ' (fun i => damage (v.state i) k n) N
  rw [sum_range_succ,hv] at ht
  exact congrArg (· / (N:ℝ)) (add_right_cancel ht).symm

theorem weather_rev (v : Track L) (N k n : ℕ) : weather (v.back N) N k n = shade v N k n := by
  rw [weather,shade,← Finset.sum_range_reflect (fun i => damage (v.state i) k n)]
  congr 1
  exact sum_congr rfl fun i _ => by simp [Track.back,show N-(i+1)=N-1-i by omega]

theorem fee_rev (hv : v.state N = v.state 0) (k n : ℕ) (s z : ℝ) (W : M (Site L)) :
    fee (v.back N) N k n s z (trace (Wᵀ * Wᵀᵀ)) = fee v N k n s z (trace (W * Wᵀ)) := by
  rw [fee,fee,weather_rev,weather_eq hv,Track.back_loss,transpose_transpose,Matrix.trace_mul_comm]

theorem fee_pos (h : v.Valid p N) (s z : ℝ) (hs : 0 < s) (hz : z < 1) (k n : ℕ)
    (W : M (Site L)) : 0 ≤ fee v N k n s z (trace (W * Wᵀ)) := by
  have hh := sub_pos.mpr hz
  have ha := h.loss_pos
  have ht := traceCoeff_pos
  have hl := localTax_pos
  have hw : 0 ≤ weather v N k n := div_nonneg
    (sum_nonneg fun i _ => sum_nonneg fun j _ => bad_pos _ _ _ _) (Nat.cast_nonneg _)
  have hm : 0 ≤ trace (W*Wᵀ) := by rw [← hs_rows]; exact sum_nonneg fun _ _ => norm2_pos _
  unfold fee; positivity

end Dyson.Bloch
