module
public import Dyson.Core.BoxFlux.Block

@[expose] public section
noncomputable section
namespace Dyson.Core.BoxFlux
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Revelation Filter Topology Pass Sweeps Dilute Bridge Dyson.Core.Geometry Shelter Diamagnetic
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n d k r j m N : ℕ} [NeZero L] {B C D : Finset (Site L)}
variable {x y : Site L} {e : Edge L} {g : Edge L × Bool} {l u w : Strip L}
variable {p b s z h a c : ℝ} {V F : Edge L → ℝ} {f : Site L → ℝ}
variable {σ τ : Spin (Site L)} {hp : p ∈ Set.Icc (0:ℝ) 1}

open Arch Real

abbrev Query (L : ℕ) := Fin (Nat.log 2 L + 1) × Site L

def breach (r : ℕ) (i : Query L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Event L (many L hp n).Ω :=
  fun j B => (r:ℝ)/2^i.1.val < |boxAvg (2^i.1.val) (axisFlux B (tape L hp n j)) i.2|

def storm (L r : ℕ) (s : ℝ) := ((Nat.log 2 L:ℝ)+1)*L^3*(4*exp s*exp (-((r:ℝ)/2)))

theorem gust (hL : 3 ≤ L) (hs : Bracket s k) (hh : 0 ≤ h) (r : ℕ) :
    ∀ᶠ j in atTop, ∀ hp : dt s k j ∈ Set.Icc (0:ℝ) 1,
      Bridge.prob (many L hp (slices k j)).trial (exp (-h))
        (fun i B => ¬Calm (axisFlux B (tape L hp (slices k j) i)) (Nat.log 2 L) r) ≤
        storm L r s := by
  have h₁ (i : Query L) :
      ∀ᶠ j in atTop, ∀ hp : dt s k j ∈ Set.Icc (0:ℝ) 1,
      Bridge.prob (many L hp (slices k j)).trial (exp (-h)) (breach r i hp (slices k j)) ≤
        4*exp s*exp (-((r:ℝ)/2)) := by
    have hn := (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (Nat.le_of_lt_succ i.1.isLt)).trans (lower_dyadic L).1
    unfold breach
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using! box_tail hL hs hh hn i.2 r
  filter_upwards [eventually_all.mpr h₁] with j hj
  intro hp
  have hz : exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  apply (prob_union hz univ (fun i => breach r i hp (slices k j)) ?_).trans
  · simpa only [storm,nsmul_eq_mul,card_univ,Query,Fintype.card_prod,Fintype.card_fin,volume,
      Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
      sum_le_card_nsmul univ _ _ (fun i _ => hj i hp)
  intro i B hf
  unfold Calm at hf
  push Not at hf
  obtain ⟨q,hq,x,hx⟩ := hf
  exact ⟨(⟨q,Nat.lt_succ_of_le hq⟩,x),mem_univ _,hx⟩

def rush (L r : ℕ) (s : ℝ) := (L:ℝ)^3 * (exp (120*s)/(2:ℝ)^r)

theorem burst (L : ℕ) [NeZero L] (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : 120*p ≤ 1)
    (ht : p*n ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) (r : ℕ) :
    Bridge.prob (many L hp n).trial z (fun i _ => ¬Fast p r (tape L hp n i)) ≤
      rush L r s := by
  let X (x : Site L) := fun (i : (many L hp n).Ω) (_ : Finset (Site L)) =>
    (2:ℝ)^r ≤ Bridge.col (boostAt Set.univ p (tape L hp n i)) x
  apply (prob_union hz univ X ?_).trans
  · have hh (x : Site L) (_ : x ∈ univ) :
        Bridge.prob (many L hp n).trial z (X x) ≤ exp (120*s)/(2:ℝ)^r := by
      obtain ⟨ha,hb⟩ := tape_ok L hp n
      have hu := (ha.boost_col hp hs Set.univ hb x).mono
        (Real.exp_le_exp.mpr (show 120*p*n ≤ 120*s by linarith))
      rw [le_div_iff₀ (by positivity),mul_comm,Bridge.prob,← assess_scale]
      refine le_trans ?_ (hu.limit.assess_le hz ∅)
      refine assess_mono _ _ hz fun i B _ => ?_
      split
      next he => rw [mul_one]; exact he
      rw [mul_zero]; exact hu.pos _
    simpa only [nsmul_eq_mul,card_univ,volume,Nat.cast_pow,rush] using
      sum_le_card_nsmul _ _ _ hh
  intro i B hf
  unfold Fast at hf
  push Not at hf
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,mem_univ _,hx⟩

end Dyson.Core.BoxFlux
