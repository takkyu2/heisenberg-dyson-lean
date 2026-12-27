module
public import Dyson.Core.Shelves.Tickets

@[expose] public section
noncomputable section
namespace Dyson.Core.Shelves
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
variable {l v : Strip L} {u : ℕ}

theorem high_tower (hd : 100 ≤ d) (hl : 6*rangeAt d N < L) (_hj : j ≤ N)
    (he : ∀ n ∈ Icc j N, ¬ miss 0 d n l v B x) :
    Tower (Safe B 0 d l v) x (rangeAt d j) (2*rangeAt d N) := by
  have hu : 20*d ≤ rangeAt d j := Nat.mul_le_mul_left _ (unit_size d j)
  intro r hr hm
  by_contra hn
  obtain ⟨k,h₁,h₂⟩ := range_choice (by omega : 0 < d) (hu.trans hr)
  have hk : j ≤ k := by
    by_contra! hf; have := range_mono d (show k+1≤j from hf);omega
  have hh : k ≤ N := by
    by_contra! hf
    have := range_mono d (show N+1 ≤ k from hf)
    have := range_jump d N
    omega
  exact he k (mem_Icc.mpr ⟨hk,hh⟩) (caseAt hn hd (by omega) h₁ h₂)

theorem supported (h : Order L m k n s z hp T W) (hc : Arch.Frozen m)
    (hl : 6*rangeAt (blockSize m) N < L) (hj : j ≤ N) (x : Site L) :
    Bridge.prob (many L hp n).trial z (fun i B => Arch.thin L m B ∧
      ¬ Tower (Safe B 0 (blockSize m) (T i) (W i)) x (rangeAt (blockSize m) j)
        (2*rangeAt (blockSize m) N)) ≤ ∑ v ∈ Icc j N, safeRate v := by
  apply le_trans _ (sum_le_sum (s:=Icc j N) (fun v _ => miss_bound h hc v x))
  apply prob_union (h.check N).field
  rintro i B ⟨ha,hb⟩
  by_contra! he
  exact hb (high_tower (block_min m) hl hj fun v hv ht => he v hv ⟨ha,ht⟩)

def failed (L m n N k : ℕ) [NeZero L] (v : Strip L) (B : Finset (Site L)) :=
  Arch.thin L m B ∧ (tooMany n v ∨
    ¬∀ x, Tower (Safe B 0 (blockSize m) (headAt k v) (suffix k v)) x
      (rangeAt (blockSize m) N) (2*rangeAt (blockSize m) N))

theorem failure (h : Order L m k n s z hp T W) (hc : Arch.Frozen m)
    (hl : 6*rangeAt (blockSize m) N < L) (hn : 0 < n) (hv : size L*(4*p) ≤ δ) :
    Bridge.prob (many L hp n).trial z (fun i => failed L m n N k (tape L hp n i)) ≤
      δ + (L:ℝ)^3 * safeRate N := by
  have ht := tape_ok L hp n
  have hz := (h.check N).field
  have hh := marks_rare ht.1 ht.2 hn hz hv
  have he := prob_union (a₀:=(many L hp n).trial) hz univ (issueAt N T W m)
    (X:=fun i B => Arch.thin L m B ∧ ¬∀ x, Tower (Safe B 0 (blockSize m) (T i) (W i)) x
      (rangeAt (blockSize m) N) (2*rangeAt (blockSize m) N))
    (by
      rintro i B ⟨ha,hb⟩
      by_contra! hf
      exact hb fun x => at_scale (block_min _) hl (fun hu => hf x (mem_univ x) ⟨ha,hu⟩))
  have hb := he.trans (sum_le_card_nsmul _ _ _ (fun x _ => miss_bound h hc N x))
  rw [nsmul_eq_mul,card_univ,volume,Nat.cast_pow] at hb
  apply le_trans _ (add_le_add hh hb)
  unfold Bridge.prob;rw [← assess_add]
  apply assess_mono _ _ hz
  intro i B _
  have : NeZero k := ⟨by
    intro he
    have := h.setup.low
    rw [he,Nat.cast_zero,mul_zero] at this
    exact (short_unit m).1.not_ge this⟩
  simp only [failed,h.split,(split_parts (h.first i)).1,(split_parts (h.first i)).2]
  split_ifs <;> norm_num
  grind

end Dyson.Core.Shelves
