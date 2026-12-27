module
public import Dyson.Bloch.Anneal

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L]

open Pass Network Ports Exposure HalfPlane Sweeps Sweeps.Circuit Dilute Filter
attribute [local irreducible] Dyson.Core.Geometry.choices Dyson.Core.Geometry.debit

variable {i N U k r n m T : ℕ} {s p z δ : ℝ} {a : Circuit L}

variable {u E : ℝ}

def endCap (L : ℕ) [NeZero L] (i k r : ℕ) (s u z E : ℝ) :=
  2*(1/(1-z))/(L:ℝ)^3 + 4*traceCoeff/(s*k) + localTax*k^2/s * clockCap L i (2*r) s u E +
    hazard i k + E/8

def dayCap (L : ℕ) [NeZero L] (i k r : ℕ) (s u z E : ℝ) :=
  (∑ j ∈ range (2*r+1), z^(j+1) * clockCap L i (j+1) s u E) +
    2 * endCap L i k r s u z E

theorem Tame.endCap (h : Tame L N i p z) (ha : Built p N a) (hn : 0 < N)
    (hw : Window L k n) (hv : Window L 200 m) (hs : 0 < s)
    (hr : Band (↑(2*r:ℕ)*s) u) :
    assess a.trial z ∅ (fun y B =>
      fee (a.track y B) N k n s z (momentCost (a.track y B) N (2*r) s u m)) ≤
      (L:ℝ)^3 * Dyson.Bloch.endCap L i k r s u z (err L p N) := by
  have hz : z ∈ Set.Icc (0:ℝ) 1 := ⟨h.range.1,h.range.2.le⟩
  have hl' := (ha.checked h.speed).fee hz ∅
  have hm := h.moment ha hn hv hr
  have hw' := h.weather ha hn hw
  have hh := localTax_pos
  unfold Dyson.Bloch.fee
  rw [assess_add,assess_add,assess_add,assess_const _ _ hz,assess_div,assess_scale,assess_scale]
  refine (add_le_add (add_le_add (add_le_add (add_le_add_left (mul_div_cancel₀ (2*(1/(1-z))) (volume_pos L).ne').ge _)
    (mul_le_mul_of_nonneg_left hm (by positivity))) hw')
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl' (by positivity))
      (by norm_num))).trans_eq ?_
  unfold Dyson.Bloch.endCap; ring

theorem Tame.receipt (h : Tame L N i p z) (ha : Built p N a) (hn : 0 < N)
    (hw : Window L k n) (hv : Window L 200 m) (hs : 0 < s)
    (hr : 0 < r) (hb : ∀ j : ℕ, 0 < j → Band (j*s) u) :
    assess a.trial z ∅ (fun y B =>
      Dyson.Bloch.receipt (a.track y B) N k n m r s z u) ≤
      (L:ℝ)^3 * dayCap L i k r s u z (err L p N) := by
  unfold Dyson.Bloch.receipt dayCap
  rw [assess_add,assess_sum _ _ _ _ (fun j y B =>
    z^(j+1) * momentCost (a.track y B) N (j+1) s u m),assess_scale,mul_add,Finset.mul_sum]
  apply add_le_add
  · refine sum_le_sum fun j _ => ?_
    rw [assess_scale,mul_left_comm ((L:ℝ)^3)]
    exact mul_le_mul_of_nonneg_left (h.moment ha hn hv (hb _ (by omega))) (pow_nonneg h.range.1 _)
  · rw [mul_left_comm ((L:ℝ)^3)]
    exact mul_le_mul_of_nonneg_left (h.endCap ha hn hw hv hs (hb _ (by omega))) zero_le_two

theorem Tame.token (h : Tame L (4*T) i p z) (ha : Built p (4*T) a) (hn : 0 < T)
    (hw : Window L k n) (hv : Window L 200 m)
    (hp : 0 < p) (hs : (↑(4*T:ℕ):ℝ)*p = s)
    (hr : 0 < r) (hb : ∀ j : ℕ, 0 < j → Band (j*s) u) :
    ∑ x, assess a.trial z ∅ (Dyson.Bloch.token a z (4*T) x) ≤
      (L:ℝ)^3 * dayCap L i k r s u z (err L p (4*T)) := by
  have hh := ha.checked h.speed
  rw [← assess_sum]
  refine le_trans ?_ (h.receipt ha (by omega) hw hv (by rw [← hs]; positivity) hr hb)
  refine assess_mono _ _ ⟨h.range.1,h.range.2.le⟩ ?_
  intro y B hc
  have he : (a.track y B).state (4*T) = (a.track y B).state 0 := by
    rw [hh.state,Trial.next,hc.2.1,track,start]
  have ht := receipt_bound (m := m) (hh.valid y B) he (sharp_track ha h.speed y B)
    hw hp (by linarith [h.speed]) hn h.range hr hs hb
  simpa only [Dyson.Bloch.token,track,start] using ht

end Dyson.Bloch
