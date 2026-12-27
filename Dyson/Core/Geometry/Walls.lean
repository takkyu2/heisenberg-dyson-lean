module
public import Dyson.Core.Geometry.Counting

/-! From sparse tests to long obstructing paths. The restriction on
the total number of blocked sites is retained throughout. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Geometry
open Finset Exposure
open scoped Classical
attribute [local irreducible] ball witnesses choices

variable {L m : ℕ} [NeZero L] {Ω : Type} [Fintype Ω] {a : Trial (Site L) Ω} {z b : ℝ}

def holes (B : Finset (Site L)) : Region := fun x => proj L x ∉ B

def SmallTests (a : Trial (Site L) Ω) (z : ℝ) (m : ℕ) (b : ℝ) :=
  ∀ T, T.Nonempty → Sparse T → a.small z T m ≤ b^T.card

def wallRate (b : ℝ) := (choices:ℝ)^4 * b^6

theorem wallRate_nonneg (b : ℝ) : 0 ≤ wallRate b := by unfold wallRate; positivity

def wallAt (p : Point) (n : ℕ) (B : Finset (Site L)) :=
  ∃ q, Wall B p q ∧ ¬near p q (spanAt n)

def goodSets (x : Site L) (n : ℕ) :=
  (witnesses n x).filter fun S => S.card = 6*2^n ∧ Sparse S

theorem SmallTests.wall (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (hl : 3*spanAt n < L) (p : Point) :
    a.event z (fun B => wallAt p n B ∧ B.card ≤ m) ≤ wallRate b ^ (2^n) := by
  let U := goodSets (proj L p) n
  have hu (B : Finset (Site L)) (hb : wallAt p n B ∧ B.card ≤ m) :
      ∃ S ∈ U, S ⊆ B ∧ B.card ≤ m := by
    obtain ⟨⟨q,hq,ht⟩,hs⟩ := hb
    obtain ⟨S,hs',hb,_,hc,hh⟩ := extract hq ht hl
    exact ⟨S,mem_filter.mpr ⟨hs',hc,hh⟩,hb,hs⟩
  apply (a.event_union hz U (fun S B => S ⊆ B ∧ B.card ≤ m) hu).trans
  have he (S) (hs : S ∈ U) :
      a.event z (fun B => S ⊆ B ∧ B.card ≤ m) ≤ (b^6)^(2^n) := by
    obtain ⟨hc,hp⟩ := (mem_filter.mp hs).2
    have ht := h S (card_pos.mp (by rw [hc]; positivity)) hp
    rw [hc,pow_mul] at ht
    unfold Trial.event
    unfold Trial.small at ht
    convert ht using 1
    exact congrArg (a.statistic z) (funext fun i => by congr 1)
  apply (sum_le_card_nsmul U _ _ he).trans
  rw [nsmul_eq_mul,wallRate,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : U.card ≤ (witnesses n (proj L p)).card := card_filter_le _ _
  exact_mod_cast ht.trans (witness_count _ _)

theorem SmallTests.fence (h : SmallTests a z m b) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {n r d : ℕ} (hl : 3*spanAt n < L) (hd : spanAt n ≤ d) (c : Point) :
    a.event z (fun B => ¬NoWall c r (holes B) d ∧ B.card ≤ m) ≤
      vol r * wallRate b ^ (2^n) := by
  have hu (B : Finset (Site L)) (hb : ¬NoWall c r (holes B) d ∧ B.card ≤ m) :
      ∃ p ∈ cube c r, wallAt p n B ∧ B.card ≤ m := by
    obtain ⟨hw,hm⟩ := hb
    unfold NoWall at hw; push Not at hw
    obtain ⟨p,q,hpq,he⟩ := hw
    have hh : Wall B p q := hpq.mono (fun i hi => not_not.mp hi.2)
    exact ⟨p,mem_cube.mpr hpq.first.1,⟨q,hh,fun h => he (h.mono hd)⟩,hm⟩
  apply (a.event_union hz (cube c r) (fun p B => wallAt p n B ∧ B.card ≤ m) hu).trans
  exact (sum_le_card_nsmul _ _ _ (fun i _ => h.wall hz hl i)).trans_eq
    (by rw [nsmul_eq_mul,card_real])

end Dyson.Core.Geometry
