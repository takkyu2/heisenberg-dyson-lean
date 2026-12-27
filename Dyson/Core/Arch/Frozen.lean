module
public import Dyson.Core.Arch.Broad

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

def quota (m : ℕ) := exp 1024*rateBase m

def Frozen (m : ℕ) :=
  Sufficient m ∧ quota m ∈ Set.Icc (0:ℝ) 1 ∧ (tax (blockSize m):ℝ)*quota m^27 ≤ 1/16

theorem ready : ∀ᶠ m in atTop, Frozen m := by
  let c : ℝ := 16*((10*2^100)^3*(choices:ℝ)^4)*(exp 1024)^27
  filter_upwards [sufficient,dyad_top.eventually (eventually_ge_atTop (exp 1024)),
    dyad_top.eventually (eventually_ge_atTop c)] with m hs he hh
  have hp := dyad_pos m
  have hq : c ≤ dyad m^3 := hh.trans (le_self_pow₀ (dyad_ge m) (by decide))
  refine ⟨hs,⟨by unfold quota rateBase;positivity,?_⟩,?_⟩
  · rw [quota,rateBase,← div_eq_mul_inv,div_le_one hp];exact he
  rw [tax,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,block_eq,quota,rateBase]
  unfold c at hq
  field_simp
  linarith

def thin (L m : ℕ) [NeZero L] (B : Finset (Site L)) :=
  B.card ≤ ⌊8*smallRate m*Fintype.card (Site L)⌋₊

theorem radius_inflate (L m : ℕ) [NeZero L] :
    exp (2*gap L (smallRate m)*⌊8*smallRate m*Fintype.card (Site L)⌋₊) * smallRate m ≤
      quota m ^ 6 := by
  have ha := smallRate_pos m
  have ht := mul_le_mul_of_nonneg_left
    (Nat.floor_le (show 0 ≤ 8*smallRate m*Fintype.card (Site L) by positivity))
    (show 0 ≤ 2*gap L (smallRate m) by have := gap_pos L ha; positivity)
  rw [quota,mul_pow,← rate_scale]
  apply mul_le_mul_of_nonneg_right _ ha.le
  apply le_trans _ (le_self_pow₀ (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1024)) (by decide))
  apply exp_le_exp.mpr
  apply ht.trans_eq
  unfold gap;field_simp;ring

theorem check_sparse (hs : Bracket s m) (hc : Cold m) (hl : Large L m)
    (hm : Mesh L s m U) (hp : dt s m U ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) (edgeOf L m)) {S : Finset (Site L)}
    (hne : S.Nonempty) (hS : Sparse S) :
    Bridge.prob (many L hp (slices m U)).trial z (fun _ B => thin L m B ∧ S ⊆ B) ≤
      (quota m^6)^S.card := by
  obtain ⟨n,hw⟩ := window_exists (radius_large m) hl.width
  have hr := hc.ready hs hm.large hm.fine hm.speed hw hl.wide
  have ha := smallRate_pos m
  have h₁ := gap_pos L ha
  have h₂ : gap L (smallRate m)*S.card ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS.card) h₁.le).trans hl.wide.moving⟩
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans (edgeOf_lt _ _).le⟩
  have he := large_test ha.le hz'
    (Q:=tests L (slices m U) (dt s m U)) (fun y hy => hr.closed y ⟨hy.1,hy.2.trans hz.2⟩)
    (member (many_built L hp (slices m U)) hne hS) h₂
    ⌊8*smallRate m*Fintype.card (Site L)⌋₊
  apply le_trans _ (he.trans (pow_le_pow_left₀
    (mul_nonneg (exp_pos _).le ha.le) (radius_inflate L m) _))
  rw [Bridge.prob,Trial.small,← assess_statistic]
  apply assess_mono _ _ hz'
  intro i B _
  simp only [thin, and_comm]
  split_ifs <;> norm_num <;> tauto

end Dyson.Core.Arch
