module
public import Dyson.Core.Escape.Price

@[expose] public section
noncomputable section
namespace Dyson.Core.Escape
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}

def clipped (B : Pointed.Field) (j R : ℕ) (S : Bet) :=
  trim B ((j:ℝ)*R) (j^2*R) (profit S (R^2))

theorem gap_bound (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (δ : Contrast (together hs)) (hj : 0 < j) (hr : 0 < R)
    (hS : Local (together hs) S) (hf : Fair S) (hC : Bound S C)
    (hB : Visible (together hs) B) (hu : Soft B) (hb : Covers m k N τ B)
    (h : ∀ᶠ M in together hs, M.pool (bad m k N τ) < 1/(j:ℝ)^4) :
    |(R:ℝ)^2 * δ (stepPair S) - δ (TraceLimit.pair (clipped B j R S))| ≤
      (coefficient s * √(tail s m C) / j) * (R:ℝ)^2 := by
  have Hc := joint hs H
  have he := TraceLimit.gap δ Hc (restrict_local (hS.profit (R^2)))
    (trim_local hB (by positivity : 0 < (j:ℝ)*R) (j^2*R) (hS.profit (R^2)))
    ((lost hs hc hw H hj hr h).mono fun M ht => estimate hf hC hu hb hj hr ht)
  rw [restrict_paid,amplify δ Hc hS hf] at he
  push_cast at he
  apply he.trans
  have ht := tail_pos s m C
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul ht.le,
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  exact le_of_eq (by ring)

theorem fair_zero (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (δ : Contrast (together hs))
    (hS : Local (together hs) S) (hf : Fair S) :
    δ (stepPair S) = 0 := by
  obtain ⟨C,_,hC⟩ := hS.bdd
  apply δ.vanish
  intro ε he
  let c := coefficient s * √(tail s m C)
  obtain ⟨j,hj⟩ := exists_nat_gt (c/(ε/2))
  have hp : 0 < (j:ℝ) := lt_of_le_of_lt (by
    have := coefficient_pos s;unfold c;positivity) hj
  have hj' : 0 < j := by exact_mod_cast hp
  have hi : c / j < ε/2 := (div_lt_iff₀ hp).mpr (by
    rw [mul_comm];exact (div_lt_iff₀ (half_pos he)).mp hj)
  obtain ⟨N,τ,hτ,hN⟩ := Enclosure.common hs hc hw H (near_self 0 1)
    (by positivity : 0 < 1/(j:ℝ)^4)
  obtain ⟨B,hB,hb,hb',hpaid⟩ := (home hs hc hw H hτ N 0).get
  obtain ⟨R,hR,hr⟩ := ((main_bound hs hc hw H δ hpaid (j^2) hp (half_pos he)).and
    (eventually_gt_atTop 0)).exists
  have hK : 0 < (j:ℝ)*R := by positivity
  have hl := hR (R^2) (clipped B j R S) (trim_local hB hK _ (hS.profit _))
    (trim_bound hb hK _ _) (trim_range _ _ _ _) (trim_covered hb hK _ _)
  have hu := gap_bound hs hc hw H δ hj' hr hS hf hC hB hb hb' hN
  have hq := (abs_sub_le ((R:ℝ)^2 * δ (stepPair S))
    (δ (TraceLimit.pair (clipped B j R S))) 0)
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _)] at hq
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (R:ℝ)^2 by positivity)
  unfold c at hi
  linarith only [hq,hl,hu,mul_le_mul_of_nonneg_right hi.le (sq_nonneg (R:ℝ))]

theorem K8 (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (δ : Contrast (together hs)) : Vanish δ := by
  intro S hS
  have hx := joint hs H
  have ht := fair_zero hs hc hw H δ (hS.center hx.toFine) (fair S)
  have he : stepPair (Probe.center S) = fun M =>
      stepPair S M - rootPair (samples ahead S) M := by
    funext M
    simp only [rootPair,stepPair,pay,Probe.center,mul_sub,Avg.sub]
  obtain ⟨C,hC,hb⟩ := hS.bdd
  have hl : Local (together hs) (fun _ : Point => samples ahead S) :=
    Local.same (hS.average hx.toFine) hC (fun M a => hb.avg a)
  rwa [he,δ.sub,local_zero δ hx hl,sub_zero] at ht

end Dyson.Core.Escape
