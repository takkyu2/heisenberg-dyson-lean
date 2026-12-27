module
public import Dyson.Bloch.Unpin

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

open Pass.Track

def prime (L k : ℕ) [NeZero L] (z : ℝ) := constantPrice L 1 z + heatPrice 1 1 k
def surcharge (L k r T : ℕ) [NeZero L] (p z δ : ℝ) :=
  costCeiling L 1 k r T p z 1 δ - prime L k z

def token (a : Circuit L) (z : ℝ) (N : ℕ) (x : Site L) (y : a.Ω) (B : Finset (Site L)) :=
  rootReturn ((a.track y B).pipe 0 N) z x B

theorem prime_pos (hz : z < 1) (k : ℕ) : 0 ≤ prime L k z := by
  have := Pass.fee_pos
  have := Pass.mass_pos
  have := sub_pos.mpr hz
  unfold prime constantPrice heatPrice; positivity

theorem surcharge_pos (k r T : ℕ) (p z : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ surcharge L k r T p z δ := by
  have := Pass.fee_pos
  rw [surcharge,costCeiling,prime,sub_nonneg]
  refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
  all_goals simp only [lossPrice,errorPrice,err,stray,scale]; positivity

theorem price_prime (v : Track L) (hv : v.Valid p (4*T)) (x : Site L)
    (k r n : ℕ) (z : ℝ) :
    prime L k z ≤ v.price {x} k r n T z 1 := by
  have hc {u : Track L} (hu : u.Valid p (4*T)) : 0 ≤ u.cloud {x} r n T := by
    refine sum_nonneg fun i _ => sum_nonneg fun t ht =>
      add_nonneg ?_ (bad_pos _ _ _ _)
    have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
    exact sum_nonneg fun _ _ => by split; exact le_rfl; exact (hu.prefix ht').forward.nonneg _ _
  have := Pass.fee_pos
  have := hc hv
  have := hc hv.reverse
  have := hv.loss_pos
  rw [Track.price,prime,card_singleton]
  refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
  all_goals simp only [lossPrice,errorPrice]; positivity

theorem token_le (ha : Checked p (4*T) a)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (ht : Timing p T k r) (hw : Window L r n)
    {x : Site L} {y : a.Ω} {B : Finset (Site L)}
    (hc : Candidate (a.trial.wire y) {x} B) :
    token a z (4*T) x y B ≤ (a.track y B).price {x} k r n T z 1 := by
  have hu := (ha.valid y B).prefix le_rfl
  obtain ⟨_,hb,hs,hv⟩ := port_return _ (split_ports {x}) hz hu.forward hu.backward
  rw [token,rootReturn,ite_eq_right (show x ∉ B from fun hx =>
    disjoint_left.mp hc.1 hx (mem_singleton_self _)),restart,hv]
  apply (ha.valid y B).return_bound ht hw _ _ (single_overlap x _) zero_le_one hb hs ⟨hz.1,hz.2.le⟩
  · rw [track,start]; exact hc.1.symm
  · rw [ha.state,Trial.next,hc.2.1]; exact hc.1.symm

theorem token_lower (ha : Checked p N a) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    a.trial.fully z {x} ≤ 2 * assess a.trial z {x} (token a z N x) := by
  have he := ha.full.port _ (split_ports {x}) hz
  rw [card_singleton,pow_one,Nat.cast_one,div_one] at he
  refine he.trans (mul_le_mul_of_nonneg_left (assess_mono _ _ ⟨hz.1,hz.2.le⟩ ?_) zero_le_two)
  intro y B hc
  rw [token,rootReturn,ite_eq_right (show x ∉ B from fun hx =>
    disjoint_left.mp hc.1 hx (mem_singleton_self _)),restart]

theorem token_estimate (ha : Built p (4*T) a) (hp : 120*p ≤ 1)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (ht : Timing p T k r) (hw : Window L r n)
    (hδ : 0 ≤ δ) (hb : Risk L (4*T) p z r n δ) (x : Site L) {b : ℝ}
    (hx : a.trial.fully z {x} ≤ b) :
    a.trial.fully z {x} ≤ 2 * assess a.trial z ∅ (token a z (4*T) x) +
      (2*prime L k z+b)*b + 2*surcharge L k r T p z δ := by
  have hh := ha.checked hp
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.le⟩
  refine unpin a hz' x (d := fun y B => (a.track y B).price {x} k r n T z 1 - prime L k z)
    (prime_pos hz.2 _) (surcharge_pos _ _ _ _ _ hδ) ?_ ?_ (token_lower hh hz x) ?_ hx
  · intro y B _
    rw [token,rootReturn]
    split
    · exact le_rfl
    · exact (restart_bound ((hh.valid _ _).prefix le_rfl).forward hz x).1
  · intro y B hc
    exact ⟨sub_nonneg.mpr (price_prime _ (hh.valid y B) x k r n z),
      (token_le hh hz ht hw hc).trans_eq (by ring)⟩
  · rw [assess_sub,assess_const _ _ hz',surcharge]
    have he := ha.price_le hp hz' hb zero_le_one {x} k
    rw [card_singleton] at he
    exact sub_le_sub he le_rfl

end Dyson.Bloch
