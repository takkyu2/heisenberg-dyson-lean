module
public import Dyson.Core.Pass.Timing

/-! Absorbing the gradient term after averaging over the middle
quarter. The endpoint of the reverse application is the transpose
of the same period. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Pass.Track
open Finset Matrix Dyson.Core.Geometry Network

variable {L r n k T : ℕ} [NeZero L] {p A z : ℝ} {S : Finset (Site L)}
variable {a : Track L} {v : Site L → ℝ}

theorem Valid.faults (ha : a.Valid p (4*T)) (hs : Disjoint S (a.state 0)) :
    ∑ i ∈ range T, Pass.faults S (a.state (T+i+1)) (a.pipe 0 (T+i+1)) r n ≤
      a.cloud S r n T := by
  unfold Pass.faults cloud
  rw [Finset.sum_comm]
  refine sum_le_sum fun x hx => ?_
  have hh := ha.sub_errors (r := r) (n := n) (disjoint_left.mp hs hx)
    (show T+1+T ≤ 4*T+1 by omega)
  simp only [outlay,spread,show ∀ j, T+1+j = T+j+1 by intro j; omega] at hh
  exact hh

theorem Valid.quarter (ha : a.Valid p (4*T)) (ht : Timing p T k r) (hw : Window L r n)
    (hs : Disjoint S (a.state 0)) (ho : Overlap S r A) (hA : 0 ≤ A) (hv : Bounded v) :
    T*a.charge S T v ≤ T*(mode S v + a.provision S k r n T A) +
      p*T*(∑ i ∈ range T, a.testCost (4*T) v (T+i+1))/4 + 2*a.cloud S r n T := by
  have hh (i) (hi : i ∈ range T) := ha.at_time ht hw hs ho hA hv
    (show T ≤ T+i+1 by omega) (by have := mem_range.mp hi; omega)
  have he := sum_le_sum hh
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← Finset.sum_div,
    ← Finset.mul_sum] at he
  have hb := ha.faults (r := r) (n := n) hs
  linarith

def share (a : Track L) (S : Finset (Site L)) (k r n T : ℕ) (A : ℝ) :=
  a.provision S k r n T A + a.loss (4*T)/4 + 2*a.cloud S r n T / T

theorem Valid.charge_pos (ha : a.Valid p (4*T)) (S : Finset (Site L)) (hv : Bounded v) :
    0 ≤ a.charge S T v := by
  have hg := (ha.prefix le_rfl).bounded hv
  rw [charge,flag_dot]
  exact add_nonneg (div_nonneg (norm2_pos _) (by norm_num))
    (sum_nonneg fun i _ => (hg i).1)

theorem Valid.absorb (ha : a.Valid p (4*T)) (ht : Timing p T k r) (hw : Window L r n)
    (hs : Disjoint S (a.state 0)) (ho : Overlap S r A) (hA : 0 ≤ A) (hv : Bounded v)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    z * a.charge S T v ≤ mode S v + a.share S k r n T A +
      energy (a.pipe 0 (4*T)) z v / 2 := by
  have hh := mul_le_mul_of_nonneg_left (ha.quarter ht hw hs ho hA hv) hz.1
  have hb := ha.budget ht.pos.le hv hz (show T+T ≤ 4*T by omega)
  have hp : 0 < (T:ℝ) := by exact_mod_cast ht.time
  have hu := mul_le_mul_of_nonneg_left hb hp.le
  have hc : 0 ≤ a.cloud S r n T :=
    sum_nonneg fun i hi => ha.errors_pos (disjoint_left.mp hs hi)
  have hd := ha.loss_pos
  have hM := mass_pos
  have hf := fee_pos
  have hh' : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => (hv i).1
  have h0 : 0 ≤ (T:ℝ)*(mode S v + a.provision S k r n T A) := by
    unfold mode provision bound; positivity
  have he := mul_le_of_le_one_left h0 hz.2
  have hl := mul_le_of_le_one_left hc hz.2
  unfold share
  apply le_of_mul_le_mul_left _ hp
  have hi : (T:ℝ) * (2*a.cloud S r n T / T) = 2*a.cloud S r n T :=
    mul_div_cancel₀ _ hp.ne'
  linarith

end Dyson.Core.Pass.Track
