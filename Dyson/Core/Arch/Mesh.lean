module
public import Dyson.Core.Arch.Frozen
public import Dyson.Core.Arch.Tape

@[expose] public section
noncomputable section
namespace Dyson.Core.Arch
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge Dyson.Core.Geometry
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball
variable {L : ℕ} [NeZero L] {d n m j k N : ℕ}
variable {B : Finset (Site L)} {x y : Site L} {p b s z ρ δ : ℝ} {l u : Strip L}
variable {F G H : Ticket L} {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω}
variable {t w : Ω → Strip L} {A : Finset (Site L) → Prop}
attribute [local irreducible] book choices
set_option exponentiation.threshold 600


open Dilute Sweeps
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {U : ℕ}

abbrev Rows (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :=
  (many L hp n).Ω → Strip L

structure Order (L m k n : ℕ) [NeZero L] (s z : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (t w : Rows L hp n) : Prop where
  setup : Setup L (blockSize m) k n s (shortTime m) p z
  split : ∀ i, tape L hp n i = t i ++ w i
  first : ∀ i, edges (t i) = rounds L k
  check : ∀ N, Check (many L hp n).trial z p (blockSize m) N t w (thin L m) (quota m)

theorem order (hs : Bracket s m) (hc : Frozen m) (hl : Spacious L m)
    (hm : Mesh L s m U) (hp : dt s m U ∈ Set.Icc (0:ℝ) 1)
    (ht : dt s m U ≤ shortTime m)
    (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L m)) :
    ∃ k, ∃ t w : Rows L hp (slices m U), Order L m k (slices m U) s z hp t w := by
  have hn := slices_pos m hm.large
  have hv : dt s m U*slices m U=s := div_mul_cancel₀ _ (by positivity)
  obtain ⟨k,hk,hb,hg⟩ := split_time (hs.time hm.large).pos ht (short_le hs) hv
  obtain ⟨t,w,htw,he,hnoise⟩ := early L hp hk
  have hz' : z ∈ Set.Ico (0:ℝ) 1 := ⟨hz.1,hz.2.trans_lt (edgeOf_lt _ _)⟩
  have hzz := Set.Ico_subset_Icc_self hz'
  refine ⟨k,t,w,⟨block_min _,hl.room,short_unit _,hb,hg.trans (short_le hs),hv.le,hp,
    by linarith [hm.speed],hz'⟩,htw,he,?_⟩
  intro N
  refine ⟨hzz,hc.2.1,block_min _,fun S hS hsp _ =>
    check_sparse hs hc.1.1 hl.big hm hp hz hS hsp,?_⟩
  intro S ha
  have hsig := hc.1.signals hs hm.large hg
  have hi : rateBase m ≤ quota m := le_mul_of_one_le_left (rate_unit m).1.le
    (one_le_exp_iff.mpr (by norm_num))
  have hu := tape_ok L hp (slices m U)
  let d := blockSize m
  have he' (i) := ((hnoise d i).add ((hu.1.boost_col hp hm.speed (zone d i) hu.2 i).scale
    (show (0:ℝ) ≤ ((2:ℝ)^d)⁻¹ by positivity))).mono
    (hsig.trans (pow_le_pow_left₀ (rate_unit m).1.le hi 108))
  apply prob_cost hzz (t := tape L hp (slices m U)) S _ (zone d)
    (fun i hi j hj hij => zones_disjoint (ha i hi j hj hij)) (fun i _ => he' i)
  intro r B h i hi
  simpa only [flags,htw,d,Bridge.col] using alarm_one hp.1 (h i hi)

variable {T W : Rows L hp n} {i : (many L hp n).Ω}

theorem Order.scene (h : Order L m k n s z hp T W)
    (hi : active (many L hp n).trial i B) (hf : ¬tooMany n (tape L hp n i)) :
    Scene B (T i) (W i) (blockSize m) k n s (shortTime m) p z := by
  obtain ⟨ha,hb⟩ := tape_ok L hp n
  refine ⟨h.setup,h.first i,?_,?_,?_⟩
  · rw [← h.split];exact hb _
  · rw [← h.split];exact (ha.last B i).trans hi.2.1
  rw [← h.split];exact le_of_not_gt hf

theorem Order.broad (h : Order L m k n s z hp T W) (hc : Frozen m)
    (hs : 3*rangeAt (blockSize m) N < L)
    (hr : room (blockSize m) N ≤ share N * Fintype.card (Site L))
    (hn : 0 < n) (hv : size L * (4*p) ≤ δ) :
    let d := blockSize m
    let D := rangeAt d N
    Bridge.prob (many L hp n).trial z (fun i B => thin L m B ∧
      (tooMany n (tape L hp n i) ∨ (¬∀ x, Tower (Safe B p d (T i) (W i)) x D D) ∨
        (active (many L hp n).trial i B ∧
          spread d * (Relax.area B p d (T i) (W i) D).card < (L:ℝ)^3))) ≤
        δ + Fintype.card (Site L)*safeRate N + (N+1:ℝ)*safeRate N := by
  intro d D
  have hm := h.check N
  have ht := tape_ok L hp n
  have hh := marks_rare ht.1 ht.2 hn hm.field hv
  apply le_trans _ (add_le_add (add_le_add hh (hm.crack hc.2.2)) (hm.fail hc.2.2 hr))
  unfold Bridge.prob
  rw [← assess_add,← assess_add]
  apply assess_mono _ _ hm.field
  intro j B _
  have hd (ha : thin L m B) (hf : ¬tooMany n (tape L hp n j))
      (h₁ : ¬crack (thin L m) T W p d N j B) (h₂ : ¬fail (thin L m) T W p d N j B) :
      (∀ x, Tower (Safe B p d (T j) (W j)) x D D) ∧
        (active (many L hp n).trial j B → (L:ℝ)^3 ≤ spread d * (Relax.area B p d (T j) (W j) D).card) :=
    ⟨every ha h₁ hm.wide hs,fun hj => Arch.broad (h.scene hj hf) ha h₂ hs⟩
  unfold D d at *
  split_ifs <;> norm_num <;> grind

end Dyson.Core.Arch
