module
public import Dyson.Bloch.Weather
public import Dyson.Bloch.ReturnTail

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

variable {r : ℕ}
theorem cycle_flow (h : v.Valid p N) (hv : v.state N = v.state 0) :
    Flow (v.state 0) (v.state 0) (v.pipe 0 N) := by
  have hh := h.prefix le_rfl
  rwa [hv] at hh

theorem tail_total (h : v.Valid p N) (hv : v.state N = v.state 0)
    (hk : Window L k n) (hp : 0 < p) (hn : 0 < N)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (r : ℕ) :
    let U := v.pipe 0 N
    let B := v.state 0
    let W := trim B (U^r)
    ∑ x, z*((W * U) *ᵥ remain B U z r x) x ≤
      2 * fee v N k n (N*p) z (trace (W*Wᵀ)) := by
  intro U B W
  have hu : Flow B B U := cycle_flow h hv
  have hw := flow_pow hu r
  have ht (x) := remain_bound hu hz x r
  have ha := feed_total h hk hp hn hz (trim_packet hw) (trim_flow hw).backward
    _ (fun x => (ht x).1) (fun x => (ht x).2)
  have hc (x) : Packet ((v.back N).state 0) (Wᵀ x) := by
    simp only [Track.back,tsub_zero,hv,W,trim_rev hw]
    exact trim_packet hw.transpose x
  have hb := feed_total h.reverse hk hp hn hz hc (trim_flow hw).transpose.backward
    _ (fun x => (ht x).1) (fun x => (ht x).2)
  rw [v.reverse,fee_rev hv] at hb
  simp only [energy_transpose] at hb
  have he := sum_le_sum (s := univ) fun x _ => remain_energy hu hz x r
  have hh := he.trans hb
  have hd := fee_pos h ((N:ℝ)*p) z (by positivity) hz.2 k n W
  apply ha.trans
  change fee v N k n (N*p) z (trace (W*Wᵀ)) +
    (∑ x, energy U z (remain B U z r x))/4 ≤ _
  change (∑ x, energy U z (remain B U z r x)) ≤ fee v N k n (N*p) z (trace (W*Wᵀ)) +
    (∑ x, energy U z (remain B U z r x))/4 at hh
  linarith only [hh,hd]

theorem trace_return (h : v.Valid p N) (hv : v.state N = v.state 0)
    (hk : Window L k n) (hp : 0 < p) (hn : 0 < N)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hr : 0 < r) :
    ∑ x, rootReturn (v.pipe 0 N) z x (v.state 0) ≤
    (∑ i ∈ range (2*r+1), z^(i+1) * trace ((vacant v N)^(i+1))) +
      2 * fee v N k n (N*p) z (trace ((vacant v N)^r*((vacant v N)^r)ᵀ)) := by
  have hu := cycle_flow h hv
  have he := sum_le_sum (s := univ) fun x _ => remain_return hu hz x r
  rw [Finset.sum_add_distrib,sum_comm] at he
  apply he.trans
  rw [vacant,trim_power hu hr]
  refine add_le_add (le_of_eq ?_) (tail_total h hv hk hp hn hz r)
  exact sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

def receipt (v : Track L) (N k n m r : ℕ) (s z u : ℝ) :=
  (∑ i ∈ range (2*r+1), z^(i+1) * momentCost v N (i+1) s u m) +
    2 * fee v N k n s z (momentCost v N (2*r) s u m)

theorem receipt_bound {l m : ℕ} {u : ℝ}
    (h : v.Valid p (4*l)) (hv : v.state (4*l) = v.state 0)
    (he : Sharp v p (4*l)) (hk : Window L k n) (hp : 0 < p) (hp' : p ≤ 1/2) (hl : 0 < l)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hr : 0 < r)
    (hs : (↑(4*l:ℕ):ℝ)*p = s) (hb : ∀ j : ℕ, 0 < j → Band (j*s) u) :
    ∑ x, rootReturn (v.pipe 0 (4*l)) z x (v.state 0) ≤ receipt v (4*l) k n m r s z u := by
  subst s
  apply (trace_return h hv hk hp (by omega) hz hr).trans
  unfold receipt
  refine add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mat_trace h hl hp' he (by omega) (hb _ (by omega)) _) (pow_nonneg hz.1 _)) ?_
  have := localTax_pos
  unfold fee
  gcongr
  exact mat_hs h hl hp' he hr (hb _ (by omega)) _

end Dyson.Bloch
