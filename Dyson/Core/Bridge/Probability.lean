module
public import Dyson.Core.Bridge.Enumerate
public import Dyson.Core.Bridge.Buffer

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}


abbrev Event (L : ℕ) (Ω : Type) := Ω → Finset (Site L) → Prop

def prob (a : Trial (Site L) Ω) (z : ℝ) (X : Event L Ω) :=
  assess a z ∅ fun r B => if X r B then 1 else 0

variable {X Y : Event L Ω}

theorem prob_mono (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ r B, X r B → Y r B) : prob a₀ z X ≤ prob a₀ z Y := by
  refine assess_mono _ _ hz (fun r B _ => ?_)
  have hh := h r B
  split_ifs <;> norm_num
  tauto

theorem prob_one (hz : z ∈ Set.Icc (0:ℝ) 1) (X : Event L Ω) : prob a₀ z X ≤ 1 := by
  apply le_trans _ (assess_const a₀ ∅ hz 1).le
  refine assess_mono _ _ hz fun _ _ _ => ?_
  split <;> norm_num

theorem prob_union (hz : z ∈ Set.Icc (0:ℝ) 1) {ι : Type}
    (S : Finset ι) (Y : ι → Event L Ω) (h : ∀ r B, X r B → ∃ i ∈ S, Y i r B) :
    prob a₀ z X ≤ ∑ i ∈ S, prob a₀ z (Y i) := by
  unfold prob
  rw [← assess_sum]
  refine assess_mono _ _ hz fun r B _ => ?_
  have hp (i : ι) : 0 ≤ if Y i r B then (1:ℝ) else 0 := by split <;> simp
  split
  next he =>
    obtain ⟨i,hi,hh⟩ := h r B he
    simpa only [hh,↓reduceIte] using single_le_sum (f := fun i => if Y i r B then (1:ℝ) else 0)
      (fun i _ => hp i) hi
  exact sum_nonneg (fun _ _ => hp _)

theorem prob_cost (hz : z ∈ Set.Icc (0:ℝ) 1) {c : ℝ} (S : Finset (Site L))
    (g : Site L → Ω → ℝ) (U : Site L → Set (Edge L))
    (hu : (↑S : Set (Site L)).PairwiseDisjoint U)
    (hc : ∀ i ∈ S, Cost a₀ t (U i) (g i) c)
    (h : ∀ r B, X r B → ∀ i ∈ S, 1 ≤ g i r) :
    prob a₀ z X ≤ c^S.card := by
  have hl := Cost.disjoint S U g (fun _ => c) hc hu
  rw [prod_const] at hl
  apply le_trans _ (hl.assess_le hz ∅)
  refine assess_mono _ _ hz fun r B _ => ?_
  split
  next he => simpa using Finset.prod_le_prod₀ (s := S) (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1)) (h r B he)
  exact prod_nonneg (fun i hi => (hc i hi).pos _)

structure Tests (a : Trial (Site L) Ω) (z p : ℝ) (d : ℕ)
    (t w : Ω → Strip L) (ρ : ℝ) : Prop where
  field : z ∈ Set.Icc (0:ℝ) 1
  small : ρ ∈ Set.Icc (0:ℝ) 1
  wide : 100 ≤ d
  scatter : ∀ S, S.Nonempty → Sparse S → S.card^128 ≤ 6^128*L → a.fully z S ≤ (ρ^6)^S.card
  alarms : ∀ S, Apart d S →
    prob a z (fun r _ => ∀ x ∈ S, Alarm p d (t r) (w r) x) ≤ (ρ^108)^S.card

theorem Tests.ticket (h : Tests a₀ z p d t w ρ) (hl : ((2:ℕ)^n)^128 ≤ L)
    {G : Ticket L} (hg : Tally d n G) :
    prob a₀ z (fun r B => ValidTicket B p d (t r) (w r) G) ≤ (ρ^27)^(2^n) := by
  obtain ⟨hc,hs,hp⟩ := hg
  by_cases hh : 2^n ≤ 4*G.2.card
  · refine (prob_mono h.field (fun _ _ h => h.2)).trans ((h.alarms G.2 hp).trans ?_)
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one h.small.1 h.small.2 (by omega)
  have ht : G.1.card^128 ≤ 6^128*L := by
    apply (Nat.pow_le_pow_left (show G.1.card ≤ 6*2^n by omega) 128).trans
    rw [mul_pow]; exact Nat.mul_le_mul_left _ hl
  have hu := h.scatter _ (card_pos.mp (by omega : 0 < G.1.card)) hs ht
  have he : prob a₀ z (fun _ B => G.1 ⊆ B) = a₀.fully z G.1 := by
    rw [prob,Trial.fully_eq,← assess_statistic]; congr 1
    funext r B; split <;> simp_all only
  refine (prob_mono h.field (Y := fun _ B => G.1 ⊆ B) (fun _ _ h => h.1)).trans ?_
  rw [he]
  apply hu.trans
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_of_le_one h.small.1 h.small.2 (by omega)

def flags (p : ℝ) (d : ℕ) (l u : Strip L) (x : Site L) :=
  noise x l + ((2:ℝ)^d)⁻¹ * col (boostAt (zone d x) p (l++u)) x

theorem alarm_one (hp : 0 ≤ p) (h : Alarm p d l u x) : 1 ≤ flags p d l u x := by
  unfold flags
  by_cases he : still x l
  · have ht : (2:ℝ)^d ≤ col (boostAt (zone d x) p (l++u)) x :=
      le_of_not_gt fun hh => h ⟨he,hh⟩
    apply le_add_of_nonneg_of_le (noise_nonneg _ _)
    rwa [le_inv_mul_iff₀ (by positivity),mul_one]
  apply le_add_of_le_of_nonneg (le_of_not_gt he)
  exact mul_nonneg (by positivity) (zero_le_one.trans (col_one (boost_major _ hp _) _))

theorem alarm_test {a : Trial (Site L) Ω} {a' : Trial (Site L) Ψ}
    {w' : Ψ → Strip L} (h : Program p a t) (h' : Program p a' w')
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : 120*p ≤ 1)
    (he : ∀ r, edges (t r) = rounds L k)
    (hu : ∀ r, edges (concat t w' r) = rounds L n)
    (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hb : 24*p*k + ((2:ℝ)^d)⁻¹*Real.exp (120*p*n) ≤ ρ^108)
    (S : Finset (Site L)) (ha : Apart d S) :
    prob (a.seq a') z (fun r _ => ∀ x ∈ S, Alarm p d (t r.1) (w' r.2) x) ≤
      (ρ^108)^S.card := by
  have hc (i) := (((h.noise he d i).before h.shape a' w').add
    (((h.seq h').boost_col hp hs (zone d i) hu i).scale
      (show (0:ℝ) ≤ ((2:ℝ)^d)⁻¹ by positivity))).mono hb
  exact prob_cost hz (t := concat t w') S (fun i r => flags p d (t r.1) (w' r.2) i)
    (zone d) (fun i hi j hj hij => zones_disjoint (ha i hi j hj hij))
    (fun i _ => hc i) (fun _ _ hm i hi => alarm_one hp.1 (hm i hi))

end Dyson.Core.Bridge
