module
public import Dyson.Puncture.Test

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m t N j k K T U i : ℕ} [NeZero L] {a b z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}

structure Span (L : ℕ) [NeZero L] (i : ℕ) : Prop where
  wide : Wide L (tight i) (length i)
  width : 40*radiusAt i < L
  room : 2*(3/2*tight i)*Fintype.card (Site L) + length i*((separated L (length i)).size:ℝ) ≤
    ((cut L (tight i) - 2:ℕ):ℝ)

theorem span_large (hc : Cold i) :
    ∀ᶠ L : ℕ in atTop, ∀ _ : NeZero L, Span L i := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (tight_pos i)
  filter_upwards [wide_eventually (tight_pos i) (by linarith [hc.small,tight_le i])
    (show 0 < length i by unfold length; omega),eventually_gt_atTop (40*radiusAt i),
    ht.eventually (eventually_ge_atTop ((length i:ℝ)*(↑((2*spacing (length i)+1)^3:ℕ))+3))]
    with L hw hl he hL
  refine ⟨hw hL,hl,?_⟩
  have hv : (L:ℝ) ≤ Fintype.card (Site L) := by
    rw [volume,Nat.cast_pow]
    exact le_self_pow₀ (by exact_mod_cast NeZero.pos L) (by decide)
  have hb : (length i:ℝ)*((separated L (length i)).size:ℝ)+3 ≤ tight i*Fintype.card (Site L) :=
    he.trans (mul_le_mul_of_nonneg_left hv (tight_pos i).le)
  have hf : 4*tight i*Fintype.card (Site L) < (cut L (tight i):ℝ)+1 := Nat.lt_floor_add_one _
  have hj : (cut L (tight i):ℝ) ≤ ((cut L (tight i) - 2:ℕ):ℝ)+2 := by
    exact_mod_cast (show cut L (tight i) ≤ cut L (tight i) - 2 + 2 by omega)
  linarith

theorem Span.dense (w : Span L i) (hd : D.card ≤ 2) (hr : Runs D p N d)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : z ≤ endPoint L (tight i) (length i))
    (h : covered D N p (tight i) z) :
    d.trial.event z (fun B => cut L (tight i) < (B ∪ D).card) ≤ (1/2)^(length i) := by
  have hp := tight_pos i
  refine le_trans ?_ (d.trial.dense_tail hz (show 0 < 3/2*tight i by positivity)
    (separated L (length i)) _ _ w.room ?_)
  · apply d.trial.statistic_mono hz
    intro B
    have := card_union_le B D
    have hm : 2 ≤ cut L (tight i) := by
      have hb := w.wide.pack
      have hf : 1 ≤ ((separated L (length i)).size:ℝ) := by
        exact_mod_cast (show 1 ≤ (2*spacing (length i)+1)^3 by exact Nat.succ_le_of_lt (by positivity))
      have hn : (2:ℝ) ≤ length i := by exact_mod_cast (show 2 ≤ length i by unfold length; omega)
      exact_mod_cast (show (2:ℝ) ≤ cut L (tight i) from (le_trans hn
        (le_mul_of_one_le_right (by positivity) hf)).trans ((le_add_of_nonneg_left
        (by positivity)).trans hb))
    split_ifs <;> first | (solve | norm_num) | omega
  · intro P hs hc
    have hh := (sdiff hd (show 6 ≤ P.card by rw [hc]; unfold length; omega)).2
    have ha := h _ (asks hr hh ((apart_sparse hs hc).sub sdiff_subset) sdiff_disjoint)
    have hm := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_card (show P \ D ⊆ P from sdiff_subset)).trans_eq hc))
      (gap_pos L hp).le
    have hk : gap L (tight i) * (P \ D).card ≤ 1-z := hm.trans (by unfold endPoint at he; linarith)
    refine le_trans ?_ ((ha hk).trans (density_rate hd hc))
    rw [Trial.fully_eq]
    change _ ≤ d.trial.fully z (P \ D)
    rw [Trial.fully_eq]
    apply d.trial.statistic_mono hz
    intro B
    have : P ⊆ B → P \ D ⊆ B := fun h => Subset.trans sdiff_subset h
    split_ifs <;> first | (solve | norm_num) | tauto

end Dyson.Puncture
