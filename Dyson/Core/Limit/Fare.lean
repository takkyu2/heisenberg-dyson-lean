module
public import Dyson.Core.Limit.Gradient

@[expose] public section
noncomputable section
namespace Dyson.Core.Limit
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
open Islands (free gauge paid current displacement slack)
open Journey (onHop signal entry price project Slope major)
open Extension (fourth)
open Tie (smooth remainder)
open Smooth (inc)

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
variable {Hc : ColdLimit s φ}

variable {U₁ : Stream}

def fare (m k : ℕ) (U : Stream) (M : Model) :=
  M.flow fun e => paid m k value e * U M e

def cash (s : ℝ) (m : ℕ) := 5*Extension.constant s m*√(fund s)

theorem fare_le (hb : Booked s m k M) (hc : Arch.Frozen m)
    (he : energy (M:=M) value ≤ fund s) (hU : M.flow (fun e => U₁ M e^4) ≤ X) :
    |fare m k U₁ M| ≤ cash s m * √(√X) := by
  apply (M.flow.abs_le _).trans
  simp only [abs_mul]
  have := Extension.constant_nn s m
  exact (Islands.paid_pair hb hc value (U₁ M)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (by positivity))
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hU)) (Extension.fourth_nn _ _) (by unfold cash;positivity))

def clipped (m k : ℕ) (C : ℝ) : Stream := fun M e => cap C (Islands.current m k 0 e)

theorem clipped_le (hC : 0 < C) (e : Step M) (m k : ℕ) :
    |clipped m k C M e| ≤ C := cap_bound hC _

theorem zero_clip (hC : 0 < C) : cap C 0 = 0 :=
  by simp [cap,hC.le,neg_nonpos.mpr hC.le]

theorem clipped_free (hC : 0 < C) (he : e.1.i ∈ e.1.B) (m k : ℕ) :
    clipped m k C M e = 0 := by
  have ht : Islands.current m k 0 e = 0 := by
    rcases e with ⟨a,y⟩
    by_contra h
    exact Islands.free_current h he
  rw [clipped,ht,zero_clip hC]

theorem clipped_paid (hC : 0 < C) (e : Step M) (m k : ℕ) :
    paid m k value e * clipped m k C M e =
      remainder m k M e.1 * (Ledger.one (Well m k e.1)*clipped m k C M e) := by
  by_cases h : Islands.current m k 0 e = 0
  · simp [clipped,h,zero_clip hC]
  have he := mul_left_cancel₀ h (Islands.paid_value value e)
  rw [he]
  have ht : slack m k value e.1 = remainder m k M e.1 * Ledger.one (Well m k e.1) := by
    by_cases hh : Well m k e.1 <;>
      simp [slack,remainder,smooth,Extension.cut,Extension.extend,Ledger.one,hh]
  rw [ht,mul_assoc]

def collect (m k : ℕ) (C : ℝ) : Pointed.Field := reduce (screen m k (clipped m k C))

theorem collect_visible (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (hC : 0 < C) : Visible (together hs) (collect m k C) := by
  obtain ⟨S,hS,hb,he⟩ := (current_mark hs hc hw H).cap hC
  have hf : Visible (together hs) (fun M a => Ledger.one (Well m k a)) :=
    flag (Tie.known hs hc hw H) id
  have ht : Visible (together hs) (samples ahead S) :=
    ⟨hS.average (joint hs H).toFine,C,hC,fun _ a => hb.avg a⟩
  have hh : collect m k C = fun M a => Ledger.one (Well m k a) * samples ahead S M a := by
    funext M a
    simp only [collect,reduce,project,screen,clipped,he,Avg.scale]
    rfl
  rw [hh];exact hf.mul ht

theorem difference (hC : 0 < C) (B : Pointed.Field) (M : Model) (m k : ℕ) :
    fare m k (clipped m k C) M -
      bracket (fun M a => remainder m k M a * B M a) (collect m k C) M =
    fare m k (fun M e => clipped m k C M e * (1-B M e.1)) M := by
  rw [fare,bracket,fare,flow_eq,flow_eq,← Avg.sub]
  apply congrArg M.pool.op;funext a
  rw [collect,reduce,project,← Avg.scale,← Avg.sub]
  apply congrArg M.Fresh.op;funext y
  rw [← mul_assoc,clipped_paid hC]
  unfold screen;ring

theorem mask_fourth (hb : Escape.Soft B) (hp : Escape.Covers m k N τ B)
    (hC : 0 < C) (M : Model) :
    M.flow (fun e => (clipped m k C M e*(1-B M e.1))^4) ≤
      C^4*M.pool (Escape.bad m k N τ) := by
  rw [← flow_start,← Avg.scale]
  apply M.flow.mono;intro e
  let x := clipped m k C M e
  have hx : |x| ≤ C := cap_bound hC _
  have he : |x*(1-B M e.1)| ≤ C := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hb ..).2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (hb ..).1)).trans hx
  by_cases h : Spans m k N τ 0 e.1
  · by_cases hi : e.1.i ∈ e.1.B
    · simp [clipped_free hC hi,Escape.bad,h,Ledger.one]
    simp [hp M e.1 ⟨h,hi⟩,Escape.bad,h,Ledger.one]
  rw [Escape.bad,Ledger.one,ite_eq_left h,mul_one,← (by decide : Even 4).pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) he _

theorem suppressed (hb : Escape.Soft B) (hp : Escape.Covers m k N τ B)
    (hC : 0 < C) (hk : Booked s m k M) (hc : Arch.Frozen m) (hu : energy (M:=M) value ≤ fund s)
    (hm : M.pool (Escape.bad m k N τ) < ε) :
    |fare m k (clipped m k C) M -
      bracket (fun M a => remainder m k M a * B M a) (collect m k C) M| ≤
      cash s m * √(√(C^4*ε)) := by
  rw [difference hC]
  exact fare_le (U₁:=fun M e => clipped m k C M e * (1-B M e.1)) hk hc hu
    ((mask_fourth hb hp hC M).trans (mul_le_mul_of_nonneg_left hm.le (by positivity)))

theorem clipped_silent (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {δ : Contrast (together hs)} (hδ : Vanish δ) (hC : 0 < C) :
    δ (fare m k (clipped m k C)) = 0 := by
  apply δ.approx;intro ε he
  obtain ⟨η,hη,ht⟩ := tiny (C^4) (cash s m) he
  obtain ⟨N,τ,hτ,hN⟩ := Enclosure.common hs hc hw H (near_self 0 1) hη
  obtain ⟨B,_,hb,hp,hq⟩ := (home hs hc hw H hτ N 0).get
  refine ⟨_,hq.cancel δ hδ _ (collect_visible hs hc hw H hC),?_⟩
  filter_upwards [hN,Shelves.booked hs hc hw H,energy_bound (joint hs H)] with M hm hk hu
  exact (suppressed (N:=N) (τ:=τ) hb hp hC hk hc hu hm).trans ht.le

theorem current_silent (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) {δ : Contrast (together hs)} (hδ : Vanish δ) :
    δ (fare m k (fun _ => Islands.current m k 0)) = 0 := by
  apply δ.approx;intro ε he
  obtain ⟨c,hc',ht⟩ := choose_cut (cash s m) (Dyadic.sumCost s m 8) he
  refine ⟨_,clipped_silent hs hc hw H hδ hc',?_⟩
  filter_upwards [Shelves.booked hs hc hw H,energy_bound (joint hs H)] with M hk hu
  have hd := Dyadic.current_moment hk hc 0 (by decide : 0 < 8)
  simp only [(by decide : Even 8).pow_abs] at hd
  have hv := fare_le (U₁:=fun M e => Islands.current m k 0 e - clipped m k c M e)
    hk hc hu (cut_fourth M.flow _ hc' hd)
  rw [fare] at hv
  simpa only [fare,← Avg.sub,← mul_sub] using hv.trans ht.le

end Dyson.Core.Limit
